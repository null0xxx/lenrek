use crate::kernel::{
    BlobHasher, CONFIG_FILE, DeltaEntry, Entry, LawConfig, LenrekError, Result, STORE_DIR, Tree,
    is_ignored, matches_prefix, normalize_rel_path,
};
use rustix::fd::{AsFd, AsRawFd, OwnedFd};
use rustix::fs::{
    AtFlags, FileType, FlockOperation, Mode, OFlags, RawDir, RenameFlags, ResolveFlags, Stat,
    fchmod, flock, fstat, fsync, mkdirat, open, openat, openat2, readlinkat, renameat_with, statat,
    symlinkat, unlinkat,
};
use rustix::io::Errno;
use rustix::process::getuid;
use std::collections::{BTreeSet, HashSet};
use std::ffi::{CStr, CString};
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

static TMP_SEQ: AtomicU64 = AtomicU64::new(1);

pub const MAX_HEAD_BYTES: usize = 256;
pub const MAX_CONFIG_BYTES: usize = 1024 * 1024;
pub const MAX_METADATA_JSON_BYTES: usize = 16 * 1024 * 1024;

fn io_err(e: Errno) -> LenrekError {
    LenrekError::Io(std::io::Error::from_raw_os_error(e.raw_os_error()).to_string())
}

fn fsync_labeled(fd: &impl AsFd, label: &str) -> Result<()> {
    #[cfg(test)]
    fsync_fault::check(label)?;
    fsync(fd).map_err(|e| LenrekError::Io(format!("fsync {label}: {e}")))
}

pub(crate) fn fsync_dir_fd(fd: &impl AsFd, label: &str) -> Result<()> {
    fsync_labeled(fd, label)
}

#[derive(Debug)]
enum SegOpenErr {
    Errno(Errno),
    CrossDev,
    InvalidSeg,
}

fn is_valid_raw_segment(seg: &CStr) -> bool {
    let bytes = seg.to_bytes();
    !bytes.is_empty() && bytes != b"." && bytes != b".." && !bytes.contains(&b'/')
}

fn format_raw_segs<S: AsRef<CStr>>(segs: &[S]) -> String {
    segs.iter()
        .map(|s| s.as_ref().to_string_lossy())
        .collect::<Vec<_>>()
        .join("/")
}

fn open_dir_segments_raw<S: AsRef<CStr>>(
    root_fd: &impl AsFd,
    segs: &[S],
    root_dev: u64,
    resolve_flags: ResolveFlags,
) -> std::result::Result<OwnedFd, SegOpenErr> {
    if segs.is_empty() {
        let fd = openat2(
            root_fd,
            ".",
            OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC,
            Mode::empty(),
            ResolveFlags::empty(),
        )
        .map_err(SegOpenErr::Errno)?;
        let st = fstat(&fd).map_err(SegOpenErr::Errno)?;
        if st.st_dev != root_dev {
            return Err(SegOpenErr::CrossDev);
        }
        return Ok(fd);
    }
    let mut cur: Option<OwnedFd> = None;
    for seg in segs {
        let seg_c = seg.as_ref();
        if !is_valid_raw_segment(seg_c) {
            return Err(SegOpenErr::InvalidSeg);
        }
        let next = match cur.as_ref() {
            Some(c) => openat2(
                c,
                seg_c,
                OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC,
                Mode::empty(),
                resolve_flags,
            ),
            None => openat2(
                root_fd,
                seg_c,
                OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC,
                Mode::empty(),
                resolve_flags,
            ),
        }
        .map_err(SegOpenErr::Errno)?;
        // Drop previous intermediate fd immediately so at most 2 FDs are open inside this helper.
        cur = Some(next);
        let st = fstat(cur.as_ref().unwrap()).map_err(SegOpenErr::Errno)?;
        if st.st_dev != root_dev {
            return Err(SegOpenErr::CrossDev);
        }
    }
    Ok(cur.unwrap())
}

pub fn open_dir_segments_in<S: AsRef<CStr>>(
    root_fd: &impl AsFd,
    segs: &[S],
    root_dev: u64,
    resolve_flags: ResolveFlags,
) -> Result<OwnedFd> {
    open_dir_segments_raw(root_fd, segs, root_dev, resolve_flags).map_err(|e| match e {
        SegOpenErr::Errno(Errno::XDEV) => LenrekError::Invalid(format!(
            "mount boundary refused at `{}`",
            format_raw_segs(segs)
        )),
        SegOpenErr::Errno(Errno::LOOP) => {
            LenrekError::Invalid(format!("symlink refused at `{}`", format_raw_segs(segs)))
        }
        SegOpenErr::CrossDev => LenrekError::Invalid(format!(
            "cross-device directory `{}`",
            format_raw_segs(segs)
        )),
        SegOpenErr::InvalidSeg => LenrekError::Invalid(format!(
            "invalid directory segment in `{}`",
            format_raw_segs(segs)
        )),
        SegOpenErr::Errno(err) => io_err(err),
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LeafKind {
    RegularFile,
    Symlink,
    Other,
}

pub struct SafeDir {
    pub fd: OwnedFd,
    pub root_dev: u64,
}

impl SafeDir {
    pub fn open_root(path: &Path) -> Result<Self> {
        let fd = open(
            path,
            OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC,
            Mode::empty(),
        )
        .map_err(io_err)?;
        let st = fstat(&fd).map_err(io_err)?;
        Ok(Self {
            fd,
            root_dev: st.st_dev,
        })
    }

    fn open_dir_rel_raw(&self, norm: &str) -> std::result::Result<OwnedFd, SegOpenErr> {
        const FAST_PATH_MAX: usize = 3800;
        if norm.len() < FAST_PATH_MAX {
            match openat2(
                &self.fd,
                norm,
                OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC,
                Mode::empty(),
                ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS,
            ) {
                Ok(fd) => {
                    let st = fstat(&fd).map_err(SegOpenErr::Errno)?;
                    if st.st_dev != self.root_dev {
                        return Err(SegOpenErr::CrossDev);
                    }
                    return Ok(fd);
                }
                Err(Errno::NAMETOOLONG) => {
                    // Fall back to O(1)-FD segment-by-segment traversal.
                }
                Err(e) => return Err(SegOpenErr::Errno(e)),
            }
        }
        let mut segs = Vec::new();
        for seg in norm.split('/') {
            let c = CString::new(seg).map_err(|_| SegOpenErr::InvalidSeg)?;
            segs.push(c);
        }
        open_dir_segments_raw(
            &self.fd,
            &segs,
            self.root_dev,
            ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS,
        )
    }

    pub fn open_subdir(&self, rel: &str) -> Result<Self> {
        let norm = normalize_rel_path(rel)?;
        let fd = self.open_dir_rel_raw(&norm).map_err(|e| match e {
            SegOpenErr::CrossDev => {
                LenrekError::Invalid(format!("cross-device directory `{norm}`"))
            }
            SegOpenErr::InvalidSeg => LenrekError::Invalid(format!("invalid path `{norm}`")),
            SegOpenErr::Errno(err) => io_err(err),
        })?;
        Ok(Self {
            fd,
            root_dev: self.root_dev,
        })
    }

    pub fn ensure_subdir(&self, rel: &str, mode: u32) -> Result<Self> {
        let norm = normalize_rel_path(rel)?;
        let mut cur = self.dup_fd()?;
        for seg in norm.split('/') {
            match mkdirat(&cur, seg, Mode::from_bits_truncate(mode)) {
                Ok(()) | Err(Errno::EXIST) => {}
                Err(Errno::ACCESS) => {
                    ensure_dir_writable(&cur);
                    match mkdirat(&cur, seg, Mode::from_bits_truncate(mode)) {
                        Ok(()) | Err(Errno::EXIST) => {}
                        Err(e) => return Err(io_err(e)),
                    }
                }
                Err(e) => return Err(io_err(e)),
            }
            // Always confirm parent dir entry durability even on Errno::EXIST retries.
            fsync_dir_fd(&cur, &format!("ensure_subdir:{seg}"))?;
            let next = openat(
                &cur,
                seg,
                OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
                Mode::empty(),
            )
            .map_err(io_err)?;
            let st = fstat(&next).map_err(io_err)?;
            if st.st_dev != self.root_dev {
                return Err(LenrekError::Invalid("cross-device subdir".into()));
            }
            cur = next;
        }
        Ok(Self {
            fd: cur,
            root_dev: self.root_dev,
        })
    }

    pub fn dup_fd(&self) -> Result<OwnedFd> {
        openat2(
            &self.fd,
            ".",
            OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC,
            Mode::empty(),
            ResolveFlags::empty(),
        )
        .map_err(io_err)
    }

    pub fn open_parent(&self, rel: &str) -> Result<(OwnedFd, String)> {
        let norm = normalize_rel_path(rel)?;
        match norm.rsplit_once('/') {
            None => Ok((self.dup_fd()?, norm)),
            Some((parent, leaf)) => {
                let pfd = self.open_dir_rel_raw(parent).map_err(|e| match e {
                    SegOpenErr::CrossDev => LenrekError::Invalid("cross-device parent".into()),
                    SegOpenErr::InvalidSeg => {
                        LenrekError::Invalid(format!("invalid path `{norm}`"))
                    }
                    SegOpenErr::Errno(err) => io_err(err),
                })?;
                Ok((pfd, leaf.to_string()))
            }
        }
    }

    pub fn open_parent_opt(&self, rel: &str) -> Result<Option<(OwnedFd, String)>> {
        let norm = normalize_rel_path(rel)?;
        match norm.rsplit_once('/') {
            None => Ok(Some((self.dup_fd()?, norm))),
            Some((parent, leaf)) => match self.open_dir_rel_raw(parent) {
                Ok(pfd) => Ok(Some((pfd, leaf.to_string()))),
                Err(SegOpenErr::Errno(Errno::NOENT | Errno::NOTDIR | Errno::LOOP)) => Ok(None),
                Err(SegOpenErr::CrossDev) => {
                    Err(LenrekError::Invalid("cross-device parent".into()))
                }
                Err(SegOpenErr::InvalidSeg) => {
                    Err(LenrekError::Invalid(format!("invalid path `{norm}`")))
                }
                Err(SegOpenErr::Errno(err)) => Err(io_err(err)),
            },
        }
    }

    fn open_subdir_opt(&self, rel: &str) -> Result<Option<OwnedFd>> {
        let norm = normalize_rel_path(rel)?;
        match self.open_dir_rel_raw(&norm) {
            Ok(fd) => Ok(Some(fd)),
            Err(SegOpenErr::Errno(Errno::NOENT | Errno::NOTDIR | Errno::LOOP)) => Ok(None),
            Err(SegOpenErr::CrossDev) => Err(LenrekError::Invalid(format!(
                "cross-device directory `{norm}`"
            ))),
            Err(SegOpenErr::InvalidSeg) => {
                Err(LenrekError::Invalid(format!("invalid path `{norm}`")))
            }
            Err(SegOpenErr::Errno(e)) => Err(io_err(e)),
        }
    }

    pub fn open_parent_create(&self, rel: &str) -> Result<(OwnedFd, String)> {
        let norm = normalize_rel_path(rel)?;
        match norm.rsplit_once('/') {
            None => Ok((self.dup_fd()?, norm)),
            Some((parent, leaf)) => {
                let sub = self.ensure_subdir(parent, 0o755)?;
                Ok((sub.fd, leaf.to_string()))
            }
        }
    }

    pub fn leaf_kind_nofollow(&self, rel: &str) -> Result<Option<LeafKind>> {
        let norm = normalize_rel_path(rel)?;
        let (pfd, leaf) = self.open_parent(&norm)?;
        match statat(&pfd, &leaf, AtFlags::SYMLINK_NOFOLLOW) {
            Err(Errno::NOENT) => Ok(None),
            Err(e) => Err(io_err(e)),
            Ok(st) => Ok(Some(match FileType::from_raw_mode(st.st_mode as _) {
                FileType::RegularFile => LeafKind::RegularFile,
                FileType::Symlink => LeafKind::Symlink,
                _ => LeafKind::Other,
            })),
        }
    }

    pub fn create_file_excl_nofollow(&self, rel: &str, data: &[u8], mode: u32) -> Result<()> {
        let norm = normalize_rel_path(rel)?;
        let (pfd, leaf) = self.open_parent(&norm)?;
        let fd = openat(
            &pfd,
            &leaf,
            OFlags::WRONLY | OFlags::CREATE | OFlags::EXCL | OFlags::NOFOLLOW | OFlags::CLOEXEC,
            Mode::from_bits_truncate(mode),
        )
        .map_err(io_err)?;
        let res = (|| {
            write_all_fd(&fd, data)?;
            fsync_labeled(&fd, &format!("create_file_excl:{leaf}"))
        })();
        drop(fd);
        if let Err(e) = res {
            let _ = unlinkat(&pfd, &leaf, AtFlags::empty());
            return Err(e);
        }
        fsync_dir_fd(&pfd, &format!("create_file_excl_dir:{leaf}"))?;
        Ok(())
    }

    pub fn open_file_ro(&self, rel: &str) -> Result<(OwnedFd, Stat)> {
        let norm = normalize_rel_path(rel)?;
        let fd = match norm.rsplit_once('/') {
            None => openat2(
                &self.fd,
                &norm,
                OFlags::RDONLY | OFlags::NONBLOCK | OFlags::CLOEXEC,
                Mode::empty(),
                ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS,
            )
            .map_err(io_err)?,
            Some((parent, leaf)) => {
                let pfd = self.open_dir_rel_raw(parent).map_err(|e| match e {
                    SegOpenErr::CrossDev => LenrekError::Invalid("cross-device parent".into()),
                    SegOpenErr::InvalidSeg => {
                        LenrekError::Invalid(format!("invalid path `{norm}`"))
                    }
                    SegOpenErr::Errno(err) => io_err(err),
                })?;
                openat2(
                    &pfd,
                    leaf,
                    OFlags::RDONLY | OFlags::NONBLOCK | OFlags::CLOEXEC,
                    Mode::empty(),
                    ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS,
                )
                .map_err(io_err)?
            }
        };
        let st = fstat(&fd).map_err(io_err)?;
        if FileType::from_raw_mode(st.st_mode as _) != FileType::RegularFile {
            return Err(LenrekError::Invalid(format!(
                "not a regular file: `{norm}`"
            )));
        }
        if st.st_dev != self.root_dev {
            return Err(LenrekError::Invalid(format!("cross-device file `{norm}`")));
        }
        Ok((fd, st))
    }

    pub fn read_file_bytes(&self, rel: &str) -> Result<Vec<u8>> {
        let (fd, st) = self.open_file_ro(rel)?;
        let hint = usize::try_from(st.st_size).unwrap_or(0);
        read_all_fd(&fd, hint)
    }

    pub fn read_file_bytes_limited(&self, rel: &str, max_bytes: usize) -> Result<Vec<u8>> {
        let (fd, st) = self.open_file_ro(rel)?;
        read_fd_limited(&fd, &st, max_bytes, || {
            LenrekError::Invalid(format!("`{rel}` exceeds {max_bytes}-byte limit"))
        })
    }

    pub fn read_file_capped(&self, rel: &str, max_bytes: usize) -> Result<(Option<Vec<u8>>, u64)> {
        let (fd, st) = self.open_file_ro(rel)?;
        if st.st_size < 0 || (st.st_size as u64) > max_bytes as u64 {
            return Ok((None, st.st_size.max(0) as u64));
        }
        let hint = usize::try_from(st.st_size)
            .unwrap_or(0)
            .min(max_bytes)
            .min(65536);
        let mut out = Vec::with_capacity(hint);
        let mut chunk = [0u8; 16384];
        loop {
            match rustix::io::read(&fd, &mut chunk) {
                Ok(0) => break,
                Ok(n) => {
                    if out.len().saturating_add(n) > max_bytes {
                        return Ok((None, (out.len() + n) as u64));
                    }
                    out.extend_from_slice(&chunk[..n]);
                }
                Err(Errno::INTR | Errno::AGAIN) => continue,
                Err(e) => return Err(io_err(e)),
            }
        }
        let len = out.len() as u64;
        Ok((Some(out), len))
    }

    fn open_file_ro_opt(&self, rel: &str) -> Result<Option<(String, OwnedFd, Stat)>> {
        let norm = normalize_rel_path(rel)?;
        let (pfd_owned, leaf) = match norm.rsplit_once('/') {
            None => (None, norm.as_str()),
            Some((parent, leaf)) => match self.open_dir_rel_raw(parent) {
                Ok(pfd) => (Some(pfd), leaf),
                Err(SegOpenErr::Errno(Errno::NOENT)) => return Ok(None),
                Err(SegOpenErr::Errno(Errno::LOOP)) => {
                    return Err(LenrekError::Tampered(format!(
                        "symlink refused at `{norm}`"
                    )));
                }
                Err(SegOpenErr::CrossDev) => {
                    return Err(LenrekError::Tampered(format!(
                        "cross-device directory `{parent}`"
                    )));
                }
                Err(SegOpenErr::InvalidSeg) => {
                    return Err(LenrekError::Invalid(format!("invalid path `{norm}`")));
                }
                Err(SegOpenErr::Errno(e)) => return Err(io_err(e)),
            },
        };
        let pfd = pfd_owned.as_ref().unwrap_or(&self.fd);
        match openat2(
            pfd,
            leaf,
            OFlags::RDONLY | OFlags::NONBLOCK | OFlags::CLOEXEC,
            Mode::empty(),
            ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS,
        ) {
            Err(Errno::NOENT) => Ok(None),
            Err(Errno::LOOP) => Err(LenrekError::Tampered(format!(
                "symlink refused at `{norm}`"
            ))),
            Err(e) => Err(io_err(e)),
            Ok(fd) => {
                let st = fstat(&fd).map_err(io_err)?;
                if FileType::from_raw_mode(st.st_mode as _) != FileType::RegularFile {
                    return Err(LenrekError::Tampered(format!("not regular file `{norm}`")));
                }
                if st.st_dev != self.root_dev {
                    return Err(LenrekError::Tampered(format!("cross-device file `{norm}`")));
                }
                Ok(Some((norm, fd, st)))
            }
        }
    }

    pub fn read_file_bytes_opt(&self, rel: &str) -> Result<Option<Vec<u8>>> {
        let Some((_norm, fd, st)) = self.open_file_ro_opt(rel)? else {
            return Ok(None);
        };
        let hint = usize::try_from(st.st_size).unwrap_or(0);
        Ok(Some(read_all_fd(&fd, hint)?))
    }

    pub fn read_file_bytes_opt_limited(
        &self,
        rel: &str,
        max_bytes: usize,
    ) -> Result<Option<Vec<u8>>> {
        let Some((norm, fd, st)) = self.open_file_ro_opt(rel)? else {
            return Ok(None);
        };
        Ok(Some(read_fd_limited(&fd, &st, max_bytes, || {
            LenrekError::Tampered(format!("`{norm}` exceeds {max_bytes}-byte limit"))
        })?))
    }

    pub fn verify_blob_file(&self, expected_sha: &str) -> Result<()> {
        let (fd, _) = self.open_file_ro(expected_sha).map_err(|_| {
            LenrekError::Tampered(format!(
                "missing blob `{}`",
                &expected_sha[..12.min(expected_sha.len())]
            ))
        })?;
        let actual = hash_blob_fd(&fd)?;
        if actual != expected_sha {
            return Err(LenrekError::Tampered(format!(
                "blob digest mismatch `{expected_sha}`"
            )));
        }
        Ok(())
    }

    pub fn scan_tree(&self, law: &LawConfig) -> Result<Tree> {
        let mut tree = Tree::new();
        let mut stack = vec![String::new()];
        while let Some(prefix) = stack.pop() {
            let dir_fd = if prefix.is_empty() {
                self.dup_fd()?
            } else {
                self.open_dir_rel_raw(&prefix).map_err(|e| match e {
                    SegOpenErr::CrossDev => {
                        LenrekError::Invalid(format!("mount point `{prefix}` disallowed"))
                    }
                    SegOpenErr::InvalidSeg => {
                        LenrekError::Invalid(format!("invalid path `{prefix}`"))
                    }
                    SegOpenErr::Errno(err) => io_err(err),
                })?
            };
            for name in read_dir_names(&dir_fd)? {
                let rel = if prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{prefix}/{name}")
                };
                if is_ignored(law, &rel) {
                    continue;
                }
                let rel = normalize_rel_path(&rel)?;
                let st = statat(&dir_fd, &name, AtFlags::SYMLINK_NOFOLLOW).map_err(io_err)?;
                match FileType::from_raw_mode(st.st_mode as _) {
                    FileType::Symlink => {
                        if rel == CONFIG_FILE {
                            return Err(LenrekError::Invalid(
                                "lenrek.toml cannot be a symlink".into(),
                            ));
                        }
                        let raw = readlinkat(&dir_fd, &name, Vec::new()).map_err(io_err)?;
                        let target = String::from_utf8(raw.into_bytes()).map_err(|_| {
                            LenrekError::Invalid(format!("non-UTF-8 symlink `{rel}`"))
                        })?;
                        tree.insert(rel, Entry::Symlink { target });
                    }
                    FileType::Directory => {
                        if st.st_dev != self.root_dev {
                            return Err(LenrekError::Invalid(format!(
                                "mount point `{rel}` disallowed"
                            )));
                        }
                        stack.push(rel);
                    }
                    FileType::RegularFile => {
                        let fd = openat(
                            &dir_fd,
                            &name,
                            OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
                            Mode::empty(),
                        )
                        .map_err(io_err)?;
                        let fst = fstat(&fd).map_err(io_err)?;
                        if FileType::from_raw_mode(fst.st_mode as _) != FileType::RegularFile
                            || fst.st_dev != self.root_dev
                        {
                            return Err(LenrekError::Invalid(format!(
                                "file changed during scan `{rel}`"
                            )));
                        }
                        tree.insert(
                            rel,
                            Entry::File {
                                sha256: hash_blob_fd(&fd)?,
                                exec: (fst.st_mode & 0o111) != 0,
                            },
                        );
                    }
                    _ => {} // Special files (FIFOs/sockets/devices) are never opened.
                }
            }
        }
        Ok(tree)
    }
}

pub fn hash_blob_fd(fd: &impl AsFd) -> Result<String> {
    let mut hasher = BlobHasher::new();
    let mut chunk = [0u8; 65536];
    loop {
        match rustix::io::read(fd, &mut chunk) {
            Ok(0) => break,
            Ok(n) => hasher.update(&chunk[..n]),
            Err(Errno::INTR | Errno::AGAIN) => continue,
            Err(e) => return Err(io_err(e)),
        }
    }
    Ok(hasher.finish())
}

pub fn store_blob_streaming(
    objs: &SafeDir,
    src: &SafeDir,
    rel: &str,
    expected_sha: &str,
) -> Result<()> {
    if let Ok(st) = statat(&objs.fd, expected_sha, AtFlags::SYMLINK_NOFOLLOW) {
        if FileType::from_raw_mode(st.st_mode as _) == FileType::RegularFile {
            objs.verify_blob_file(expected_sha)?;
            let (bfd, _) = objs.open_file_ro(expected_sha)?;
            fsync_labeled(&bfd, "store_blob:existing_file")?;
            fsync_dir_fd(&objs.fd, "store_blob")?;
            return Ok(());
        }
        return Err(LenrekError::Tampered(format!(
            "non-regular object `{}`",
            &expected_sha[..12]
        )));
    }
    let (sfd, _) = src.open_file_ro(rel)?;
    let (tmp, dfd) = open_atomic_tmp_excl(&objs.fd, 0o444)?;
    let mut hasher = BlobHasher::new();
    let mut buf = [0u8; 65536];
    let res: Result<()> = (|| {
        loop {
            match rustix::io::read(&sfd, &mut buf) {
                Ok(0) => break,
                Ok(n) => {
                    hasher.update(&buf[..n]);
                    write_all_fd(&dfd, &buf[..n])?;
                }
                Err(Errno::INTR | Errno::AGAIN) => continue,
                Err(e) => return Err(io_err(e)),
            }
        }
        if hasher.finish() != expected_sha {
            return Err(LenrekError::Tampered(format!(
                "blob hash mismatch for `{rel}`"
            )));
        }
        fchmod(&dfd, Mode::from_bits_truncate(0o444)).map_err(io_err)?;
        fsync_labeled(&dfd, "store_blob:file")?;
        Ok(())
    })();
    drop(dfd);
    if let Err(e) = res {
        let _ = unlinkat(&objs.fd, &tmp, AtFlags::empty());
        return Err(e);
    }
    if let Err(e) = renameat_with(&objs.fd, &tmp, &objs.fd, expected_sha, RenameFlags::empty()) {
        let _ = unlinkat(&objs.fd, &tmp, AtFlags::empty());
        return Err(io_err(e));
    }
    fsync_dir_fd(&objs.fd, "store_blob")?;
    Ok(())
}

pub fn read_dir_raw(dir_fd: &impl AsFd) -> Result<Vec<CString>> {
    let mut names = Vec::new();
    let mut buf = [const { std::mem::MaybeUninit::<u8>::uninit() }; 8192];
    let mut rd = RawDir::new(dir_fd, &mut buf);
    while let Some(res) = rd.next() {
        let entry = res.map_err(io_err)?;
        let raw = entry.file_name();
        let bytes = raw.to_bytes();
        if bytes != b"." && bytes != b".." {
            names.push(raw.to_owned());
        }
    }
    Ok(names)
}

pub fn read_dir_names(dir_fd: &impl AsFd) -> Result<Vec<String>> {
    read_dir_raw(dir_fd)?
        .into_iter()
        .map(|raw| {
            raw.into_string()
                .map_err(|_| LenrekError::Invalid("non-UTF-8 filename".into()))
        })
        .collect()
}

fn read_fd_limited(
    fd: &impl AsFd,
    st: &Stat,
    max_bytes: usize,
    err_on_limit: impl FnOnce() -> LenrekError,
) -> Result<Vec<u8>> {
    if st.st_size < 0 || (st.st_size as u64) > max_bytes as u64 {
        return Err(err_on_limit());
    }
    let hint = usize::try_from(st.st_size)
        .unwrap_or(0)
        .min(max_bytes)
        .min(65536);
    let mut out = Vec::with_capacity(hint);
    let mut chunk = [0u8; 16384];
    loop {
        match rustix::io::read(fd, &mut chunk) {
            Ok(0) => break,
            Ok(n) => {
                if out.len().saturating_add(n) > max_bytes {
                    return Err(err_on_limit());
                }
                out.extend_from_slice(&chunk[..n]);
            }
            Err(Errno::INTR | Errno::AGAIN) => continue,
            Err(e) => return Err(io_err(e)),
        }
    }
    Ok(out)
}

pub fn read_all_fd(fd: &impl AsFd, hint: usize) -> Result<Vec<u8>> {
    let mut out = Vec::with_capacity(hint.min(65536));
    let mut chunk = [0u8; 16384];
    loop {
        match rustix::io::read(fd, &mut chunk) {
            Ok(0) => break,
            Ok(n) => out.extend_from_slice(&chunk[..n]),
            Err(Errno::INTR | Errno::AGAIN) => continue,
            Err(e) => return Err(io_err(e)),
        }
    }
    Ok(out)
}

pub fn write_all_fd(fd: &impl AsFd, mut data: &[u8]) -> Result<()> {
    while !data.is_empty() {
        match rustix::io::write(fd, data) {
            Ok(n) => data = &data[n..],
            Err(Errno::INTR | Errno::AGAIN) => continue,
            Err(e) => return Err(io_err(e)),
        }
    }
    Ok(())
}

fn open_atomic_tmp_excl(dir_fd: &impl AsFd, mode: u32) -> Result<(String, OwnedFd)> {
    let pid = std::process::id();
    for _ in 0..MAX_STAGE_ATTEMPTS {
        let tmp = format!(
            ".lenrek.tmp.{pid}.{}",
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        );
        match openat(
            dir_fd,
            &tmp,
            OFlags::WRONLY | OFlags::CREATE | OFlags::EXCL | OFlags::NOFOLLOW | OFlags::CLOEXEC,
            Mode::from_bits_truncate(mode),
        ) {
            Ok(fd) => return Ok((tmp, fd)),
            Err(Errno::EXIST) => continue,
            Err(e) => return Err(io_err(e)),
        }
    }
    Err(LenrekError::Io(
        "exhausted .lenrek.tmp.* candidate names".into(),
    ))
}

fn create_atomic_sym_excl(dir_fd: &impl AsFd, target: &str) -> Result<String> {
    let pid = std::process::id();
    for _ in 0..MAX_STAGE_ATTEMPTS {
        let tmp = format!(
            ".lenrek.sym.{pid}.{}",
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        );
        match symlinkat(target, dir_fd, &tmp) {
            Ok(()) => return Ok(tmp),
            Err(Errno::EXIST) => continue,
            Err(e) => return Err(io_err(e)),
        }
    }
    Err(LenrekError::Io(
        "exhausted .lenrek.sym.* candidate names".into(),
    ))
}

pub fn write_atomic_fsync(dir_fd: &impl AsFd, leaf: &str, bytes: &[u8], mode: u32) -> Result<()> {
    let (tmp, fd) = open_atomic_tmp_excl(dir_fd, mode)?;
    let res = (|| {
        write_all_fd(&fd, bytes)?;
        let _ = fchmod(&fd, Mode::from_bits_truncate(mode));
        fsync_labeled(&fd, "write_atomic:file")
    })();
    drop(fd);
    if let Err(e) = res {
        let _ = unlinkat(dir_fd, &tmp, AtFlags::empty());
        return Err(e);
    }
    if let Err(e) = renameat_with(dir_fd, &tmp, dir_fd, leaf, RenameFlags::empty()) {
        let _ = unlinkat(dir_fd, &tmp, AtFlags::empty());
        return Err(io_err(e));
    }
    fsync_dir_fd(dir_fd, &format!("write_atomic:{leaf}"))?;
    Ok(())
}

fn flock_retry(fd: &impl AsFd, op: FlockOperation) -> Result<()> {
    loop {
        match flock(fd, op) {
            Ok(()) => return Ok(()),
            Err(Errno::INTR) => continue,
            Err(e) => return Err(io_err(e)),
        }
    }
}

pub fn lock_exclusive(store: &SafeDir, leaf: &str) -> Result<OwnedFd> {
    let fd = match openat(
        &store.fd,
        leaf,
        OFlags::RDWR | OFlags::CREATE | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
        Mode::from_bits_truncate(0o600),
    ) {
        Ok(fd) => fd,
        Err(Errno::LOOP) => {
            return Err(LenrekError::Tampered(format!(
                "symlinked lock file `{leaf}`"
            )));
        }
        Err(Errno::ISDIR | Errno::NXIO) => {
            return Err(LenrekError::Tampered(format!(
                "non-regular lock file `{leaf}`"
            )));
        }
        Err(e) => return Err(io_err(e)),
    };
    let st = fstat(&fd).map_err(io_err)?;
    if FileType::from_raw_mode(st.st_mode as _) != FileType::RegularFile {
        return Err(LenrekError::Tampered(format!(
            "non-regular lock file `{leaf}`"
        )));
    }
    if st.st_dev != store.root_dev {
        return Err(LenrekError::Tampered(format!(
            "cross-device lock file `{leaf}`"
        )));
    }
    fchmod(&fd, Mode::from_bits_truncate(0o600)).map_err(io_err)?;
    flock_retry(&fd, FlockOperation::LockExclusive)?;
    Ok(fd)
}

pub fn lock_shared_existing(store: &SafeDir, leaf: &str) -> Result<Option<OwnedFd>> {
    match openat2(
        &store.fd,
        leaf,
        OFlags::RDONLY | OFlags::NONBLOCK | OFlags::CLOEXEC,
        Mode::empty(),
        ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS,
    ) {
        Ok(fd) => {
            let st = fstat(&fd).map_err(io_err)?;
            if FileType::from_raw_mode(st.st_mode as _) != FileType::RegularFile {
                return Err(LenrekError::Tampered(format!(
                    "non-regular lock file `{leaf}`"
                )));
            }
            if st.st_dev != store.root_dev {
                return Err(LenrekError::Tampered(format!(
                    "cross-device lock file `{leaf}`"
                )));
            }
            flock_retry(&fd, FlockOperation::LockShared)?;
            Ok(Some(fd))
        }
        Err(Errno::NOENT) => Ok(None),
        Err(Errno::LOOP) => Err(LenrekError::Tampered(format!(
            "symlinked lock file `{leaf}`"
        ))),
        Err(e) => Err(io_err(e)),
    }
}

pub enum BlobSource<'a> {
    Dir(&'a SafeDir),
    Cas(&'a SafeDir),
}

fn copy_fd_verify_sha(
    src: &impl AsFd,
    dst: &impl AsFd,
    expected_sha: &str,
    rel: &str,
) -> Result<()> {
    let mut hasher = BlobHasher::new();
    let mut buf = [0u8; 65536];
    loop {
        match rustix::io::read(src, &mut buf) {
            Ok(0) => break,
            Ok(n) => {
                hasher.update(&buf[..n]);
                write_all_fd(dst, &buf[..n])?;
            }
            Err(Errno::INTR | Errno::AGAIN) => continue,
            Err(e) => return Err(io_err(e)),
        }
    }
    if hasher.finish() != expected_sha {
        return Err(LenrekError::Tampered(format!(
            "snapshot hash mismatch while materializing `{rel}`"
        )));
    }
    Ok(())
}

pub fn materialize_tree(src: &BlobSource<'_>, tree: &Tree, dst: &SafeDir) -> Result<()> {
    for (rel, entry) in tree {
        let (pfd, leaf) = dst.open_parent_create(rel)?;
        match entry {
            Entry::File { sha256, exec } => {
                let (sfd, _) = match src {
                    BlobSource::Dir(d) => d.open_file_ro(rel)?,
                    BlobSource::Cas(c) => c.open_file_ro(sha256)?,
                };
                let mode = if *exec { 0o755 } else { 0o644 };
                let (tmp, dfd) = open_atomic_tmp_excl(&pfd, mode)?;
                let prep = (|| {
                    copy_fd_verify_sha(&sfd, &dfd, sha256, rel)?;
                    fchmod(&dfd, Mode::from_bits_truncate(mode)).map_err(io_err)
                })();
                drop(dfd);
                if let Err(e) = prep {
                    let _ = unlinkat(&pfd, &tmp, AtFlags::empty());
                    return Err(e);
                }
                if let Err(e) = renameat_with(&pfd, &tmp, &pfd, &leaf, RenameFlags::empty()) {
                    let _ = unlinkat(&pfd, &tmp, AtFlags::empty());
                    return Err(io_err(e));
                }
            }
            Entry::Symlink { target } => {
                let tmp = create_atomic_sym_excl(&pfd, target)?;
                if let Err(e) = renameat_with(&pfd, &tmp, &pfd, &leaf, RenameFlags::empty()) {
                    let _ = unlinkat(&pfd, &tmp, AtFlags::empty());
                    return Err(io_err(e));
                }
            }
        }
    }
    Ok(())
}

fn ensure_dir_writable(dir_fd: &impl AsFd) {
    if let Ok(st) = fstat(dir_fd)
        && (st.st_mode & 0o700) != 0o700
    {
        let _ = fchmod(dir_fd, Mode::from_bits_truncate(st.st_mode | 0o700));
    }
}

fn match_live_entry(
    root_dev: u64,
    pfd: &OwnedFd,
    leaf: &str,
    st: Stat,
    expected: &Entry,
) -> Result<Option<Option<OwnedFd>>> {
    let ft = FileType::from_raw_mode(st.st_mode as _);
    match expected {
        Entry::File { sha256, exec } => {
            if ft != FileType::RegularFile
                || st.st_dev != root_dev
                || ((st.st_mode & 0o111) != 0) != *exec
            {
                return Ok(None);
            }
            let fd = match openat(
                pfd,
                leaf,
                OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
                Mode::empty(),
            ) {
                Ok(fd) => fd,
                Err(Errno::NOENT | Errno::LOOP | Errno::NOTDIR | Errno::ISDIR | Errno::NXIO) => {
                    return Ok(None);
                }
                Err(e) => return Err(io_err(e)),
            };
            let fst = fstat(&fd).map_err(io_err)?;
            if FileType::from_raw_mode(fst.st_mode as _) != FileType::RegularFile
                || fst.st_dev != root_dev
                || ((fst.st_mode & 0o111) != 0) != *exec
            {
                return Ok(None);
            }
            if hash_blob_fd(&fd)? != *sha256 {
                return Ok(None);
            }
            Ok(Some(Some(fd)))
        }
        Entry::Symlink { target } => {
            if ft != FileType::Symlink {
                return Ok(None);
            }
            let raw = match readlinkat(pfd, leaf, Vec::new()) {
                Ok(raw) => raw,
                Err(Errno::NOENT | Errno::INVAL) => return Ok(None),
                Err(e) => return Err(io_err(e)),
            };
            if raw.into_bytes() != target.as_bytes() {
                return Ok(None);
            }
            Ok(Some(None))
        }
    }
}

fn entry_matches_disk(
    root_dev: u64,
    pfd: &OwnedFd,
    leaf: &str,
    st: Stat,
    expected: &Entry,
) -> Result<bool> {
    Ok(match_live_entry(root_dev, pfd, leaf, st, expected)?.is_some())
}

/// If the live entry at `rel` already exists and matches `expected`, make it durable in-place
/// without overwriting it: fsync the regular file fd for `Entry::File`, never open/follow
/// `Entry::Symlink` targets, and fsync every ancestor directory link bottom-up to `ws` using
/// O(1) simultaneously open file descriptors.
pub(crate) fn sync_preserved_live_entry(ws: &SafeDir, rel: &str, expected: &Entry) -> Result<bool> {
    let norm = normalize_rel_path(rel)?;
    let (parent_rel, leaf, pfd_owned) = match norm.rsplit_once('/') {
        None => (None, norm.as_str(), None),
        Some((parent, leaf)) => {
            let Some(fd) = ws.open_subdir_opt(parent)? else {
                return Ok(false);
            };
            (Some(parent), leaf, Some(fd))
        }
    };
    let pfd = pfd_owned.as_ref().unwrap_or(&ws.fd);
    let st = match statat(pfd, leaf, AtFlags::SYMLINK_NOFOLLOW) {
        Ok(st) => st,
        Err(Errno::NOENT) => return Ok(false),
        Err(e) => return Err(io_err(e)),
    };
    let Some(maybe_file_fd) = match_live_entry(ws.root_dev, pfd, leaf, st, expected)? else {
        return Ok(false);
    };
    if let Some(fd) = maybe_file_fd {
        fsync_labeled(&fd, "apply_delta:preserve_file")?;
    }
    if let Some(pfd) = pfd_owned {
        fsync_dir_fd(&pfd, "apply_delta:preserve_dir")?;
    }
    let mut cur = parent_rel;
    while let Some(dir_rel) = cur {
        if let Some((up, _)) = dir_rel.rsplit_once('/') {
            let up_dir = ws.open_subdir(up)?;
            fsync_dir_fd(&up_dir.fd, "apply_delta:preserve_dir")?;
            cur = Some(up);
        } else {
            break;
        }
    }
    fsync_dir_fd(&ws.fd, "apply_delta:preserve_dir")?;
    Ok(true)
}

fn ensure_no_store_delta(delta: &[DeltaEntry]) -> Result<()> {
    for d in delta {
        if d.path == STORE_DIR || matches_prefix(&d.path, STORE_DIR) {
            return Err(LenrekError::Tampered(format!(
                "delta targets store path `{}`",
                d.path
            )));
        }
    }
    Ok(())
}

pub fn preflight_delta_disk(
    ws: &SafeDir,
    delta: &[DeltaEntry],
    target_law: Option<&LawConfig>,
) -> Result<()> {
    ensure_no_store_delta(delta)?;
    let deletes: HashSet<&str> = delta
        .iter()
        .filter(|d| d.new.is_none() && !target_law.is_some_and(|c| is_ignored(c, &d.path)))
        .map(|d| d.path.as_str())
        .collect();
    for d in delta.iter().filter(|d| d.new.is_some()) {
        for (idx, _) in d.path.match_indices('/') {
            let anc = &d.path[..idx];
            if !deletes.contains(anc)
                && let Some((pfd, leaf)) = ws.open_parent_opt(anc)?
            {
                match statat(&pfd, &leaf, AtFlags::SYMLINK_NOFOLLOW) {
                    Ok(st) => {
                        if FileType::from_raw_mode(st.st_mode as _) != FileType::Directory {
                            return Err(LenrekError::Invalid(format!(
                                "ancestor `{anc}` is not a directory"
                            )));
                        }
                    }
                    Err(Errno::NOENT | Errno::NOTDIR) => {}
                    Err(e) => return Err(io_err(e)),
                }
            }
        }
        if let Some((pfd, leaf)) = ws.open_parent_opt(&d.path)? {
            match statat(&pfd, &leaf, AtFlags::SYMLINK_NOFOLLOW) {
                Ok(st) => {
                    if FileType::from_raw_mode(st.st_mode as _) == FileType::Directory {
                        check_dir_empty_after(ws, &d.path, &deletes)?;
                    } else if d.old.is_none()
                        && !entry_matches_disk(
                            ws.root_dev,
                            &pfd,
                            &leaf,
                            st,
                            d.new.as_ref().unwrap(),
                        )?
                    {
                        return Err(LenrekError::Invalid(format!(
                            "untracked entry exists at `{}`",
                            d.path
                        )));
                    }
                }
                Err(Errno::NOENT | Errno::NOTDIR) => {}
                Err(e) => return Err(io_err(e)),
            }
        }
    }
    Ok(())
}

fn check_dir_empty_after(ws: &SafeDir, root_rel: &str, deletes: &HashSet<&str>) -> Result<()> {
    let mut stack = vec![root_rel.to_string()];
    while let Some(cur) = stack.pop() {
        let sub = ws.open_subdir(&cur)?;
        for name in read_dir_names(&sub.fd)? {
            let rel = format!("{cur}/{name}");
            let st = statat(&sub.fd, &name, AtFlags::SYMLINK_NOFOLLOW).map_err(io_err)?;
            if FileType::from_raw_mode(st.st_mode as _) == FileType::Directory {
                stack.push(rel);
            } else if !deletes.contains(rel.as_str()) {
                return Err(LenrekError::Invalid(format!(
                    "directory `{root_rel}` blocked by non-deleted `{rel}`"
                )));
            }
        }
    }
    Ok(())
}

fn remove_empty_dir_tree(ws: &SafeDir, root_rel: &str) -> Result<()> {
    let mut stack = vec![root_rel.to_string()];
    let mut order = Vec::new();
    while let Some(cur) = stack.pop() {
        let sub = ws.open_subdir(&cur)?;
        ensure_dir_writable(&sub.fd);
        for name in read_dir_names(&sub.fd)? {
            let st = statat(&sub.fd, &name, AtFlags::SYMLINK_NOFOLLOW).map_err(io_err)?;
            if FileType::from_raw_mode(st.st_mode as _) == FileType::Directory {
                stack.push(format!("{cur}/{name}"));
            } else {
                return Err(LenrekError::Invalid(format!(
                    "directory `{cur}` not empty (`{name}`)"
                )));
            }
        }
        order.push(cur);
    }
    for dir_rel in order.into_iter().rev() {
        let (pfd, leaf) = ws.open_parent(&dir_rel)?;
        ensure_dir_writable(&pfd);
        match unlinkat(&pfd, &leaf, AtFlags::REMOVEDIR) {
            Ok(()) | Err(Errno::NOENT) => fsync_dir_fd(&pfd, "apply_delta:rmdir")?,
            Err(e) => return Err(io_err(e)),
        }
    }
    Ok(())
}

const MAX_STAGE_ATTEMPTS: usize = 1024;

fn next_stage_name() -> String {
    format!(
        "stage-{}-{}",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    )
}

fn stage_create_file(tmp_dir: &SafeDir, mode: u32) -> Result<(String, OwnedFd)> {
    for _ in 0..MAX_STAGE_ATTEMPTS {
        let name = next_stage_name();
        match openat(
            &tmp_dir.fd,
            &name,
            OFlags::WRONLY | OFlags::CREATE | OFlags::EXCL | OFlags::NOFOLLOW | OFlags::CLOEXEC,
            Mode::from_bits_truncate(mode),
        ) {
            Ok(fd) => return Ok((name, fd)),
            Err(Errno::EXIST) => continue,
            Err(e) => return Err(io_err(e)),
        }
    }
    Err(LenrekError::Io(
        "exhausted stage-* candidate names in .lenrek/tmp".into(),
    ))
}

fn stage_create_symlink(tmp_dir: &SafeDir, target: &str) -> Result<String> {
    for _ in 0..MAX_STAGE_ATTEMPTS {
        let name = next_stage_name();
        match symlinkat(target, &tmp_dir.fd, &name) {
            Ok(()) => return Ok(name),
            Err(Errno::EXIST) => continue,
            Err(e) => return Err(io_err(e)),
        }
    }
    Err(LenrekError::Io(
        "exhausted stage-* candidate names in .lenrek/tmp".into(),
    ))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnignoredPutMode {
    /// Forward LawStep adoption: a newly un-ignored entry must already exist on disk and match;
    /// never physically create or overwrite it.
    RequireExistingMatch,
    /// Revert or WAL recovery: preserve an already-matching live entry without physical overwrite,
    /// or materialize it from CAS if absent/stale.
    PreserveIfMatchingOrRestore,
}

pub fn apply_delta_disk(
    ws: &SafeDir,
    cas: &SafeDir,
    tmp_dir: &SafeDir,
    delta: &[DeltaEntry],
    source_law: Option<&LawConfig>,
    target_law: Option<&LawConfig>,
    unignored_put: UnignoredPutMode,
) -> Result<()> {
    ensure_no_store_delta(delta)?;
    // Phase 1: deletes deepest-first so directory replacements and empty-dir pruning work cleanly.
    // Delete entries ignored under C_target are preserved losslessly on disk.
    let mut del_list: Vec<&DeltaEntry> = delta
        .iter()
        .filter(|d| d.new.is_none() && !target_law.is_some_and(|c| is_ignored(c, &d.path)))
        .collect();
    del_list.sort_by(|a, b| {
        b.path
            .matches('/')
            .count()
            .cmp(&a.path.matches('/').count())
            .then(b.path.cmp(&a.path))
    });
    let mut parents_to_prune = BTreeSet::new();
    for d in del_list {
        let mut cur = d.path.as_str();
        while let Some((par, _)) = cur.rsplit_once('/') {
            parents_to_prune.insert(par.to_string());
            cur = par;
        }
        if let Some((pfd, leaf)) = ws.open_parent_opt(&d.path)? {
            ensure_dir_writable(&pfd);
            match unlinkat(&pfd, &leaf, AtFlags::empty()) {
                Ok(()) | Err(Errno::NOENT) => fsync_dir_fd(&pfd, "apply_delta:unlink")?,
                Err(Errno::ISDIR) => {}
                Err(e) => return Err(io_err(e)),
            }
        }
    }
    let mut prune_vec: Vec<String> = parents_to_prune.into_iter().collect();
    prune_vec.sort_by(|a, b| {
        b.matches('/')
            .count()
            .cmp(&a.matches('/').count())
            .then(b.cmp(a))
    });
    for dir in prune_vec {
        if let Some((pfd, leaf)) = ws.open_parent_opt(&dir)? {
            ensure_dir_writable(&pfd);
            match unlinkat(&pfd, &leaf, AtFlags::REMOVEDIR) {
                Ok(()) | Err(Errno::NOENT) => fsync_dir_fd(&pfd, "apply_delta:rmdir")?,
                Err(Errno::NOTEMPTY | Errno::EXIST | Errno::NOTDIR) => {}
                Err(e) => return Err(io_err(e)),
            }
        }
    }

    // Phase 2: creates/modifies shallowest-first, staging temps in .lenrek/tmp/ (never live W).
    let mut put_list: Vec<&DeltaEntry> = delta.iter().filter(|d| d.new.is_some()).collect();
    put_list.sort_by(|a, b| {
        a.path
            .matches('/')
            .count()
            .cmp(&b.path.matches('/').count())
            .then(a.path.cmp(&b.path))
    });
    for d in put_list {
        let expected = d.new.as_ref().unwrap();
        if d.old.is_none() && source_law.is_some_and(|c1| is_ignored(c1, &d.path)) {
            if sync_preserved_live_entry(ws, &d.path, expected)? {
                // Reclassifying an already-existing live entry must not physically overwrite it,
                // while still durably fsyncing its file data (regular files) and directory links.
                continue;
            }
            if unignored_put == UnignoredPutMode::RequireExistingMatch {
                return Err(LenrekError::Rejected(format!(
                    "newly un-ignored live source `{}` missing or changed during apply",
                    d.path
                )));
            }
        }
        let (pfd, leaf) = ws.open_parent_create(&d.path)?;
        ensure_dir_writable(&pfd);
        if let Ok(st) = statat(&pfd, &leaf, AtFlags::SYMLINK_NOFOLLOW)
            && FileType::from_raw_mode(st.st_mode as _) == FileType::Directory
        {
            remove_empty_dir_tree(ws, &d.path)?;
        }
        let tmp = match d.new.as_ref().unwrap() {
            Entry::File { sha256, exec } => {
                let (sfd, _) = cas.open_file_ro(sha256)?;
                let mode = if *exec { 0o755 } else { 0o644 };
                let (name, dfd) = stage_create_file(tmp_dir, mode)?;
                let prep = (|| {
                    copy_fd_verify_sha(&sfd, &dfd, sha256, &d.path)?;
                    fchmod(&dfd, Mode::from_bits_truncate(mode)).map_err(io_err)?;
                    fsync_labeled(&dfd, "apply_delta:stage_file")
                })();
                drop(dfd);
                if let Err(e) = prep {
                    let _ = unlinkat(&tmp_dir.fd, &name, AtFlags::empty());
                    return Err(e);
                }
                name
            }
            Entry::Symlink { target } => stage_create_symlink(tmp_dir, target)?,
        };
        if let Err(e) = renameat_with(&tmp_dir.fd, &tmp, &pfd, &leaf, RenameFlags::empty()) {
            let _ = unlinkat(&tmp_dir.fd, &tmp, AtFlags::empty());
            return Err(io_err(e));
        }
        fsync_dir_fd(&pfd, "apply_delta:rename")?;
    }
    Ok(())
}

fn ensure_single_segment(name: &str) -> Result<()> {
    if name.is_empty() || name == "." || name == ".." || name.contains('/') || name.contains('\0') {
        return Err(LenrekError::Invalid(format!(
            "invalid temp directory segment `{name}`"
        )));
    }
    Ok(())
}

/// Pin an immediate child directory of `parent_fd` without crossing any mount boundary
/// (including same-filesystem bind mounts) and without following symlinks.
fn open_child_dir_opath_noxdev(
    parent_fd: &impl AsFd,
    leaf: &CStr,
    expected_dev: Option<u64>,
) -> Result<(OwnedFd, Stat)> {
    let leaf_disp = leaf.to_string_lossy();
    let opath = openat2(
        parent_fd,
        leaf,
        OFlags::PATH | OFlags::DIRECTORY | OFlags::CLOEXEC,
        Mode::empty(),
        ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS | ResolveFlags::NO_XDEV,
    )
    .map_err(|e| match e {
        Errno::XDEV => LenrekError::Invalid(format!("mount boundary refused at `{leaf_disp}`")),
        Errno::LOOP => LenrekError::Invalid(format!("symlink refused at `{leaf_disp}`")),
        other => io_err(other),
    })?;
    let st = fstat(&opath).map_err(io_err)?;
    if FileType::from_raw_mode(st.st_mode as _) != FileType::Directory {
        return Err(LenrekError::Invalid(format!(
            "not a directory `{leaf_disp}`"
        )));
    }
    if let Some(dev) = expected_dev
        && st.st_dev != dev
    {
        return Err(LenrekError::Invalid(format!(
            "cross-device directory `{leaf_disp}`"
        )));
    }
    Ok((opath, st))
}

/// Promote a verified `O_PATH` directory fd to owner-RWX (`0700`) via `/proc/self/fd/<fd>`
/// without touching directory paths or following symlinks.
fn chmod_opath_0700(opath: &OwnedFd, st: Stat) -> Result<()> {
    if (st.st_mode & 0o700) != 0o700 {
        let proc_fd = format!("/proc/self/fd/{}", opath.as_raw_fd());
        std::fs::set_permissions(proc_fd, std::fs::Permissions::from_mode(st.st_mode | 0o700))?;
    }
    Ok(())
}

/// Remove a temporary directory `root_name` inside a verified `parent_fd`, including `0000`
/// and read-only subdirectories/files, using O(1) simultaneously open file descriptors.
///
/// Security boundary:
/// - Bound strictly to `(parent_fd, root_name)` and (when provided) exact `(st_dev, st_ino)`.
/// - Refuses symlinks (`RESOLVE_NO_SYMLINKS`) and mount boundaries including same-filesystem
///   bind mounts (`RESOLVE_NO_XDEV`) BEFORE any `chmod` or directory descent, starting from
///   `parent_fd` so a separate-filesystem `XDG_RUNTIME_DIR` remains supported.
pub fn remove_tree_force_in(
    parent_fd: &impl AsFd,
    root_name: &str,
    expected_id: Option<(u64, u64)>,
) -> Result<()> {
    ensure_single_segment(root_name)?;
    let parent_dev = fstat(parent_fd).map_err(io_err)?.st_dev;

    // Step 1: Pin `root_name` inside `parent_fd` with NO_SYMLINKS + NO_XDEV BEFORE any chmod.
    let (root_opath, root_st) = match openat2(
        parent_fd,
        root_name,
        OFlags::PATH | OFlags::DIRECTORY | OFlags::CLOEXEC,
        Mode::empty(),
        ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS | ResolveFlags::NO_XDEV,
    ) {
        Ok(opath) => {
            let st = fstat(&opath).map_err(io_err)?;
            (opath, st)
        }
        Err(Errno::NOENT) => return Ok(()),
        Err(Errno::XDEV) => {
            return Err(LenrekError::Invalid(format!(
                "mount boundary refused at `{root_name}`"
            )));
        }
        Err(Errno::LOOP) => {
            return Err(LenrekError::Invalid(format!(
                "symlink refused at `{root_name}`"
            )));
        }
        Err(Errno::NOTDIR) => {
            return Err(LenrekError::Invalid(format!(
                "not a directory `{root_name}`"
            )));
        }
        Err(e) => return Err(io_err(e)),
    };
    if FileType::from_raw_mode(root_st.st_mode as _) != FileType::Directory {
        return Err(LenrekError::Invalid(format!(
            "not a directory `{root_name}`"
        )));
    }
    if root_st.st_dev != parent_dev {
        return Err(LenrekError::Invalid(format!(
            "cross-device directory `{root_name}`"
        )));
    }
    if let Some((exp_dev, exp_ino)) = expected_id
        && (root_st.st_dev != exp_dev || root_st.st_ino != exp_ino)
    {
        return Err(LenrekError::Invalid(format!(
            "temp dir identity mismatch at `{root_name}`"
        )));
    }
    chmod_opath_0700(&root_opath, root_st)?;
    let root_fd = match openat2(
        parent_fd,
        root_name,
        OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC,
        Mode::empty(),
        ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS | ResolveFlags::NO_XDEV,
    ) {
        Ok(fd) => fd,
        Err(Errno::NOENT) => return Ok(()),
        Err(Errno::XDEV) => {
            return Err(LenrekError::Invalid(format!(
                "mount boundary refused at `{root_name}`"
            )));
        }
        Err(Errno::LOOP) => {
            return Err(LenrekError::Invalid(format!(
                "symlink refused at `{root_name}`"
            )));
        }
        Err(e) => return Err(io_err(e)),
    };
    let opened_st = fstat(&root_fd).map_err(io_err)?;
    if opened_st.st_dev != root_st.st_dev || opened_st.st_ino != root_st.st_ino {
        return Err(LenrekError::Invalid(format!(
            "temp dir identity changed at `{root_name}`"
        )));
    }
    drop(root_opath);
    let root_dev = opened_st.st_dev;
    ensure_dir_writable(&root_fd);

    let mut stack: Vec<Vec<CString>> = vec![Vec::new()];
    let mut dirs_to_rmdir: Vec<Vec<CString>> = Vec::new();
    let mut first_err: Option<LenrekError> = None;
    let mut record_err = |e: LenrekError| {
        if first_err.is_none() {
            first_err = Some(e);
        }
    };
    let noxdev_flags = ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS | ResolveFlags::NO_XDEV;

    while let Some(rel_segs) = stack.pop() {
        let dir_owned = if rel_segs.is_empty() {
            None
        } else {
            match open_dir_segments_raw(&root_fd, &rel_segs, root_dev, noxdev_flags) {
                Ok(fd) => {
                    ensure_dir_writable(&fd);
                    Some(fd)
                }
                Err(SegOpenErr::Errno(Errno::NOENT)) => continue,
                Err(SegOpenErr::Errno(Errno::XDEV)) => {
                    record_err(LenrekError::Invalid(format!(
                        "mount boundary refused at `{}`",
                        format_raw_segs(&rel_segs)
                    )));
                    continue;
                }
                Err(SegOpenErr::Errno(Errno::LOOP)) => {
                    record_err(LenrekError::Invalid(format!(
                        "symlink refused at `{}`",
                        format_raw_segs(&rel_segs)
                    )));
                    continue;
                }
                Err(SegOpenErr::CrossDev) => {
                    record_err(LenrekError::Invalid(format!(
                        "cross-device directory `{}`",
                        format_raw_segs(&rel_segs)
                    )));
                    continue;
                }
                Err(SegOpenErr::InvalidSeg) => {
                    record_err(LenrekError::Invalid(format!(
                        "invalid directory segment in `{}`",
                        format_raw_segs(&rel_segs)
                    )));
                    continue;
                }
                Err(SegOpenErr::Errno(e)) => {
                    record_err(io_err(e));
                    continue;
                }
            }
        };
        let dir_fd = dir_owned.as_ref().unwrap_or(&root_fd);
        let names = match read_dir_raw(dir_fd) {
            Ok(n) => n,
            Err(e) => {
                record_err(e);
                continue;
            }
        };
        for name in names {
            let st = match statat(dir_fd, name.as_c_str(), AtFlags::SYMLINK_NOFOLLOW) {
                Ok(st) => st,
                Err(Errno::NOENT) => continue,
                Err(e) => {
                    record_err(io_err(e));
                    continue;
                }
            };
            if FileType::from_raw_mode(st.st_mode as _) == FileType::Directory {
                // Verify NO_XDEV + NO_SYMLINKS + same st_dev BEFORE any chmod or descent!
                let (child_opath, child_st) =
                    match open_child_dir_opath_noxdev(dir_fd, name.as_c_str(), Some(root_dev)) {
                        Ok(pair) => pair,
                        Err(e) => {
                            record_err(e);
                            continue;
                        }
                    };
                if let Err(e) = chmod_opath_0700(&child_opath, child_st) {
                    record_err(e);
                    continue;
                }
                drop(child_opath);
                let mut child_segs = Vec::with_capacity(rel_segs.len() + 1);
                child_segs.extend(rel_segs.iter().cloned());
                child_segs.push(name);
                dirs_to_rmdir.push(child_segs.clone());
                stack.push(child_segs);
            } else {
                // Regular files, symlinks (never followed), FIFOs, sockets: unlink directly.
                match unlinkat(dir_fd, name.as_c_str(), AtFlags::empty()) {
                    Ok(()) | Err(Errno::NOENT) => {}
                    Err(e) => record_err(io_err(e)),
                }
            }
        }
    }

    for sub_segs in dirs_to_rmdir.into_iter().rev() {
        let Some((leaf, parent_segs)) = sub_segs.split_last() else {
            continue;
        };
        if parent_segs.is_empty() {
            match unlinkat(&root_fd, leaf.as_c_str(), AtFlags::REMOVEDIR) {
                Ok(()) | Err(Errno::NOENT) => {}
                Err(e) => record_err(io_err(e)),
            }
        } else {
            match open_dir_segments_raw(&root_fd, parent_segs, root_dev, noxdev_flags) {
                Ok(pfd) => match unlinkat(&pfd, leaf.as_c_str(), AtFlags::REMOVEDIR) {
                    Ok(()) | Err(Errno::NOENT) => {}
                    Err(e) => record_err(io_err(e)),
                },
                Err(SegOpenErr::Errno(Errno::NOENT)) => {}
                Err(SegOpenErr::Errno(Errno::XDEV)) => record_err(LenrekError::Invalid(format!(
                    "mount boundary refused at `{}`",
                    format_raw_segs(parent_segs)
                ))),
                Err(SegOpenErr::Errno(Errno::LOOP)) => record_err(LenrekError::Invalid(format!(
                    "symlink refused at `{}`",
                    format_raw_segs(parent_segs)
                ))),
                Err(SegOpenErr::CrossDev) => record_err(LenrekError::Invalid(format!(
                    "cross-device directory `{}`",
                    format_raw_segs(parent_segs)
                ))),
                Err(SegOpenErr::InvalidSeg) => record_err(LenrekError::Invalid(format!(
                    "invalid directory segment in `{}`",
                    format_raw_segs(parent_segs)
                ))),
                Err(SegOpenErr::Errno(e)) => record_err(io_err(e)),
            }
        }
    }

    drop(root_fd);
    match unlinkat(parent_fd, root_name, AtFlags::REMOVEDIR) {
        Ok(()) | Err(Errno::NOENT) => {}
        Err(e) => record_err(io_err(e)),
    }
    if let Some(e) = first_err {
        return Err(e);
    }
    Ok(())
}

pub const LEASE_CREATING_HEADER: &str = "lenrek-lease-v1\ncreating\n";
const MAX_LEASE_BYTES: usize = 512;

#[derive(Debug, PartialEq, Eq)]
enum LeaseState<'a> {
    PreMkdir,
    Creating,
    Active { name: &'a str, dev: u64, ino: u64 },
    Ambiguous,
}

pub fn lease_file_name(dir_name: &str) -> String {
    format!(".{dir_name}.lock")
}

fn is_valid_lease_name(name: &str) -> bool {
    ensure_single_segment(name).is_ok()
        && !name.starts_with('.')
        && !name.chars().any(|c| c.is_control() || c.is_whitespace())
}

fn parse_lease_target(lease_name: &str) -> Option<&str> {
    let target = lease_name.strip_prefix('.')?.strip_suffix(".lock")?;
    if !(target.starts_with("work-") || target.starts_with("tmp-")) {
        return None;
    }
    if !is_valid_lease_name(target) {
        return None;
    }
    Some(target)
}

fn parse_ascii_u64(s: &str) -> Option<u64> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    s.parse::<u64>().ok()
}

fn is_valid_active_prefix(rest: &str) -> bool {
    if rest.contains('\n') {
        return false;
    }
    if "active ".starts_with(rest) {
        return true;
    }
    let Some(tail) = rest.strip_prefix("active ") else {
        return false;
    };
    let mut parts = tail.split(' ');
    let Some(name) = parts.next() else {
        return false;
    };
    if !is_valid_lease_name(name) {
        return false;
    }
    let Some(dev_s) = parts.next() else {
        return true;
    };
    let Some(ino_s) = parts.next() else {
        return dev_s.is_empty() || parse_ascii_u64(dev_s).is_some();
    };
    if parts.next().is_some() {
        return false;
    }
    if parse_ascii_u64(dev_s).is_none() {
        return false;
    }
    ino_s.is_empty() || parse_ascii_u64(ino_s).is_some()
}

fn parse_lease_file(raw: &[u8]) -> LeaseState<'_> {
    let Ok(s) = std::str::from_utf8(raw) else {
        return LeaseState::Ambiguous;
    };
    if s.is_empty()
        || (s.len() < LEASE_CREATING_HEADER.len() && LEASE_CREATING_HEADER.starts_with(s))
    {
        return LeaseState::PreMkdir;
    }
    let Some(rest) = s.strip_prefix(LEASE_CREATING_HEADER) else {
        return LeaseState::Ambiguous;
    };
    if rest.is_empty() {
        return LeaseState::Creating;
    }
    let Some(line) = rest.strip_suffix('\n') else {
        if is_valid_active_prefix(rest) {
            return LeaseState::Creating;
        }
        return LeaseState::Ambiguous;
    };
    if line.contains('\n') {
        return LeaseState::Ambiguous;
    }
    let mut parts = line.split(' ');
    match (
        parts.next(),
        parts.next(),
        parts.next(),
        parts.next(),
        parts.next(),
    ) {
        (Some("active"), Some(name), Some(dev_s), Some(ino_s), None) => {
            if !is_valid_lease_name(name) {
                return LeaseState::Ambiguous;
            }
            match (parse_ascii_u64(dev_s), parse_ascii_u64(ino_s)) {
                (Some(dev), Some(ino)) => LeaseState::Active { name, dev, ino },
                _ => LeaseState::Ambiguous,
            }
        }
        _ => LeaseState::Ambiguous,
    }
}

fn read_capped_fd(fd: &impl AsFd, max_bytes: usize) -> Result<Option<Vec<u8>>> {
    let mut out = Vec::new();
    let mut chunk = [0u8; 256];
    loop {
        match rustix::io::read(fd, &mut chunk) {
            Ok(0) => return Ok(Some(out)),
            Ok(n) => {
                if out.len().saturating_add(n) > max_bytes {
                    return Ok(None);
                }
                out.extend_from_slice(&chunk[..n]);
            }
            Err(Errno::INTR | Errno::AGAIN) => continue,
            Err(e) => return Err(io_err(e)),
        }
    }
}

/// Reap crashed `work-*` and `tmp-*` directories inside a verified `parent_fd` (`.lenrek/tmp`
/// or `external_base`) using kernel `flock(LOCK_EX | LOCK_NB)` ownership leases.
///
/// - Immune to PID reuse: liveness is decided by the kernel open-file-description lock, never `/proc/<pid>`.
/// - Safe across creation-time crashes: `PreMkdir` unlinks only orphan leases (`ENOENT` target);
///   `Creating` removes only an empty `0700` owned directory (`NO_XDEV | NO_SYMLINKS`); `Active`
///   delegates to `remove_tree_force_in` with exact `(st_dev, st_ino)` and `RESOLVE_NO_XDEV`.
/// - Ambiguous or unleased entries (including `stage-*` and user files) are never touched.
pub fn reap_dead_leased_dirs_in(parent_fd: &impl AsFd) {
    let Ok(parent_st) = fstat(parent_fd) else {
        return;
    };
    let uid = getuid().as_raw();
    if FileType::from_raw_mode(parent_st.st_mode as _) != FileType::Directory
        || parent_st.st_uid != uid
        || (parent_st.st_mode & 0o077) != 0
    {
        return;
    }
    let parent_dev = parent_st.st_dev;
    // Open a fresh fd on `.` so directory scanning always starts at offset 0 without mutating `parent_fd`.
    let Ok(scan_fd) = openat2(
        parent_fd,
        ".",
        OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC,
        Mode::empty(),
        ResolveFlags::empty(),
    ) else {
        return;
    };
    let Ok(raw_names) = read_dir_raw(&scan_fd) else {
        return;
    };
    drop(scan_fd);
    for raw_name in raw_names {
        let Ok(lease_name) = raw_name.to_str() else {
            continue;
        };
        let Some(target_name) = parse_lease_target(lease_name) else {
            continue;
        };
        let Ok(lfd) = openat2(
            parent_fd,
            lease_name,
            OFlags::RDONLY | OFlags::NONBLOCK | OFlags::CLOEXEC,
            Mode::empty(),
            ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS | ResolveFlags::NO_XDEV,
        ) else {
            continue;
        };
        let Ok(lst) = fstat(&lfd) else {
            continue;
        };
        if FileType::from_raw_mode(lst.st_mode as _) != FileType::RegularFile
            || lst.st_dev != parent_dev
            || lst.st_uid != uid
            || lst.st_size < 0
            || (lst.st_size as usize) > MAX_LEASE_BYTES
        {
            continue;
        }
        if flock(&lfd, FlockOperation::NonBlockingLockExclusive).is_err() {
            // Active owner (or another reaper) holds the lease lock — never touch.
            continue;
        }
        // Re-verify the directory entry still refers to the exact locked lease inode.
        let Ok(cur_st) = statat(parent_fd, lease_name, AtFlags::SYMLINK_NOFOLLOW) else {
            continue;
        };
        if cur_st.st_dev != lst.st_dev || cur_st.st_ino != lst.st_ino {
            continue;
        }
        let Ok(Some(raw)) = read_capped_fd(&lfd, MAX_LEASE_BYTES) else {
            continue;
        };
        match parse_lease_file(&raw) {
            LeaseState::PreMkdir => {
                // Only safe to unlink the orphan lease if the directory does not exist.
                if matches!(
                    statat(parent_fd, target_name, AtFlags::SYMLINK_NOFOLLOW),
                    Err(Errno::NOENT)
                ) {
                    let _ = unlinkat(parent_fd, lease_name, AtFlags::empty());
                }
            }
            LeaseState::Creating => {
                // Creator crashed around `mkdirat` before writing `(dev, ino)` (never returned
                // `TempDirGuard`). Only remove if absent or an empty `0700` owned dir without
                // crossing mount boundaries or following symlinks.
                match openat2(
                    parent_fd,
                    target_name,
                    OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC,
                    Mode::empty(),
                    ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS | ResolveFlags::NO_XDEV,
                ) {
                    Err(Errno::NOENT) => {
                        let _ = unlinkat(parent_fd, lease_name, AtFlags::empty());
                    }
                    Ok(dir_fd) => {
                        let ok_empty = fstat(&dir_fd).ok().is_some_and(|st| {
                            FileType::from_raw_mode(st.st_mode as _) == FileType::Directory
                                && st.st_dev == parent_dev
                                && st.st_uid == uid
                                && (st.st_mode & 0o777) == 0o700
                        }) && read_dir_raw(&dir_fd)
                            .ok()
                            .is_some_and(|entries| entries.is_empty());
                        drop(dir_fd);
                        if ok_empty
                            && matches!(
                                unlinkat(parent_fd, target_name, AtFlags::REMOVEDIR),
                                Ok(()) | Err(Errno::NOENT)
                            )
                        {
                            let _ = unlinkat(parent_fd, lease_name, AtFlags::empty());
                        }
                    }
                    Err(_) => {}
                }
            }
            LeaseState::Active { name, dev, ino } => {
                if name != target_name || dev != parent_dev {
                    continue;
                }
                if remove_tree_force_in(parent_fd, target_name, Some((dev, ino))).is_ok() {
                    let _ = unlinkat(parent_fd, lease_name, AtFlags::empty());
                }
            }
            LeaseState::Ambiguous => {}
        }
    }
}

fn is_strict_stage_name(name: &str) -> bool {
    let Some(rest) = name.strip_prefix("stage-") else {
        return false;
    };
    let Some((pid_s, seq_s)) = rest.split_once('-') else {
        return false;
    };
    !pid_s.is_empty()
        && !seq_s.is_empty()
        && pid_s.bytes().all(|b| b.is_ascii_digit())
        && seq_s.bytes().all(|b| b.is_ascii_digit())
}

/// Reap orphan `stage-<digits>-<digits>` regular files and symlinks inside `.lenrek/tmp`
/// while the caller holds exclusive `.lenrek/LOCK` (`LOCK_EX`).
///
/// Never traverses or removes directories, never follows symlinks, and ignores non-UTF-8 or
/// non-matching entries.
pub fn reap_stage_files_in(tmp_dir: &SafeDir) {
    let Ok(scan_fd) = openat2(
        &tmp_dir.fd,
        ".",
        OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC,
        Mode::empty(),
        ResolveFlags::empty(),
    ) else {
        return;
    };
    let Ok(raw_names) = read_dir_raw(&scan_fd) else {
        return;
    };
    drop(scan_fd);
    for raw_name in raw_names {
        let Ok(name) = raw_name.to_str() else {
            continue;
        };
        if !is_strict_stage_name(name) {
            continue;
        }
        let Ok(st) = statat(&tmp_dir.fd, name, AtFlags::SYMLINK_NOFOLLOW) else {
            continue;
        };
        if st.st_dev != tmp_dir.root_dev {
            continue;
        }
        if matches!(
            FileType::from_raw_mode(st.st_mode as _),
            FileType::RegularFile | FileType::Symlink
        ) {
            let _ = unlinkat(&tmp_dir.fd, name, AtFlags::empty());
        }
    }
}

fn is_strict_atomic_tmp_name(name: &str) -> bool {
    let Some(rest) = name.strip_prefix(".lenrek.tmp.") else {
        return false;
    };
    let Some((pid_s, seq_s)) = rest.split_once('.') else {
        return false;
    };
    !pid_s.is_empty()
        && !seq_s.is_empty()
        && pid_s.bytes().all(|b| b.is_ascii_digit())
        && seq_s.bytes().all(|b| b.is_ascii_digit())
}

/// Reap orphan `.lenrek.tmp.<digits>.<digits>` regular files inside a verified store directory
/// while the caller holds exclusive `.lenrek/LOCK` (`LOCK_EX`).
///
/// Only unlinks regular files on `dir.root_dev`; never removes directories or symlinks, and
/// ignores non-UTF-8 or non-matching entries.
pub fn reap_atomic_tmp_files_in(dir: &SafeDir) {
    let Ok(scan_fd) = openat2(
        &dir.fd,
        ".",
        OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC,
        Mode::empty(),
        ResolveFlags::empty(),
    ) else {
        return;
    };
    let Ok(raw_names) = read_dir_raw(&scan_fd) else {
        return;
    };
    drop(scan_fd);
    for raw_name in raw_names {
        let Ok(name) = raw_name.to_str() else {
            continue;
        };
        if !is_strict_atomic_tmp_name(name) {
            continue;
        }
        let Ok(st) = statat(&dir.fd, name, AtFlags::SYMLINK_NOFOLLOW) else {
            continue;
        };
        if st.st_dev != dir.root_dev {
            continue;
        }
        if FileType::from_raw_mode(st.st_mode as _) == FileType::RegularFile {
            let _ = unlinkat(&dir.fd, name, AtFlags::empty());
        }
    }
}

#[cfg(test)]
pub(crate) fn peek_tmp_seq() -> u64 {
    TMP_SEQ.load(Ordering::Relaxed)
}

#[cfg(test)]
pub(crate) mod fsync_fault {
    use super::*;
    use std::cell::RefCell;

    #[derive(Default)]
    struct State {
        tag: Option<String>,
        remaining_failures: usize,
        log: Vec<String>,
    }

    thread_local! {
        static STATE: RefCell<State> = RefCell::new(State::default());
    }

    pub(crate) struct Guard;

    impl Drop for Guard {
        fn drop(&mut self) {
            STATE.with(|cell| {
                *cell.borrow_mut() = State::default();
            });
        }
    }

    pub(crate) fn arm(tag: &str, fail_count: usize) -> Guard {
        STATE.with(|cell| {
            let mut st = cell.borrow_mut();
            st.tag = Some(tag.to_string());
            st.remaining_failures = fail_count;
            st.log.clear();
        });
        Guard
    }

    pub(crate) fn clear_log() {
        STATE.with(|cell| cell.borrow_mut().log.clear());
    }

    pub(crate) fn take_log() -> Vec<String> {
        STATE.with(|cell| std::mem::take(&mut cell.borrow_mut().log))
    }

    pub(crate) fn check(label: &str) -> Result<()> {
        STATE.with(|cell| {
            let mut st = cell.borrow_mut();
            st.log.push(label.to_string());
            if st.tag.as_deref() == Some(label) && st.remaining_failures > 0 {
                st.remaining_failures -= 1;
                return Err(LenrekError::Io(format!(
                    "injected fsync failure at {label}"
                )));
            }
            Ok(())
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::os::unix::fs::{MetadataExt, PermissionsExt, symlink};
    use tempfile::TempDir;

    #[test]
    fn remove_tree_force_cleans_0000_tree_without_following_symlinks() {
        let tmp = TempDir::new().unwrap();
        let parent_dir = SafeDir::open_root(tmp.path()).unwrap();
        let outside = tmp.path().join("outside");
        let outside_locked = tmp.path().join("outside_locked");
        fs::create_dir_all(&outside).unwrap();
        fs::create_dir_all(&outside_locked).unwrap();
        let canary = outside.join("canary.txt");
        let locked_keep = outside_locked.join("keep.txt");
        fs::write(&canary, "outside-untouched\n").unwrap();
        fs::set_permissions(&canary, fs::Permissions::from_mode(0o600)).unwrap();
        fs::write(&locked_keep, "locked-untouched\n").unwrap();
        fs::set_permissions(&outside_locked, fs::Permissions::from_mode(0o500)).unwrap();

        let canary_meta0 = fs::symlink_metadata(&canary).unwrap();
        let locked_meta0 = fs::symlink_metadata(&outside_locked).unwrap();

        // Build nested 0000 tree with symlinks pointing outside + dangling symlink + 0000 root.
        let tree = tmp.path().join("temp_tree");
        let deep = tree.join("a/b/c");
        fs::create_dir_all(&deep).unwrap();
        let tree_meta0 = fs::symlink_metadata(&tree).unwrap();
        let locked_file = deep.join("file.txt");
        fs::write(&locked_file, "disposable\n").unwrap();
        fs::set_permissions(&locked_file, fs::Permissions::from_mode(0o000)).unwrap();
        symlink(&outside_locked, deep.join("sym_dir")).unwrap();
        symlink(&canary, tree.join("a/sym_file")).unwrap();
        symlink("/nonexistent/dangling/target", tree.join("dangling")).unwrap();
        fs::set_permissions(&deep, fs::Permissions::from_mode(0o000)).unwrap();
        fs::set_permissions(tree.join("a/b"), fs::Permissions::from_mode(0o000)).unwrap();
        fs::set_permissions(tree.join("a"), fs::Permissions::from_mode(0o000)).unwrap();
        fs::set_permissions(&tree, fs::Permissions::from_mode(0o000)).unwrap();

        remove_tree_force_in(
            &parent_dir.fd,
            "temp_tree",
            Some((tree_meta0.dev(), tree_meta0.ino())),
        )
        .unwrap();
        assert!(!tree.exists(), "0000 tree should be completely removed");

        // Verify outside canary & locked directory were never touched or chmod'd.
        let canary_meta1 = fs::symlink_metadata(&canary).unwrap();
        let locked_meta1 = fs::symlink_metadata(&outside_locked).unwrap();
        assert_eq!(canary_meta1.ino(), canary_meta0.ino());
        assert_eq!(canary_meta1.mode() & 0o777, 0o600);
        assert_eq!(fs::read_to_string(&canary).unwrap(), "outside-untouched\n");
        assert_eq!(locked_meta1.ino(), locked_meta0.ino());
        assert_eq!(locked_meta1.mode() & 0o777, 0o500);
        assert_eq!(
            fs::read_to_string(&locked_keep).unwrap(),
            "locked-untouched\n"
        );

        // Symlink at `root_name` itself must be refused BEFORE chmod/descent without touching target.
        let root_sym = tmp.path().join("root_sym");
        symlink(&outside_locked, &root_sym).unwrap();
        let sym_res = remove_tree_force_in(&parent_dir.fd, "root_sym", None);
        assert!(matches!(sym_res, Err(LenrekError::Invalid(_))));
        assert!(fs::symlink_metadata(&root_sym).is_ok());
        assert_eq!(
            fs::symlink_metadata(&outside_locked).unwrap().mode() & 0o777,
            0o500
        );
        assert_eq!(
            fs::read_to_string(&locked_keep).unwrap(),
            "locked-untouched\n"
        );
        fs::remove_file(&root_sym).unwrap();

        // Swapped directory identity mismatch must be refused BEFORE chmod/deletion.
        let swapped = tmp.path().join("swapped_dir");
        fs::create_dir(&swapped).unwrap();
        fs::write(swapped.join("precious.txt"), "do-not-delete\n").unwrap();
        fs::set_permissions(&swapped, fs::Permissions::from_mode(0o500)).unwrap();
        let swapped_meta = fs::symlink_metadata(&swapped).unwrap();
        let wrong_id = (swapped_meta.dev(), swapped_meta.ino().wrapping_add(1));
        let id_res = remove_tree_force_in(&parent_dir.fd, "swapped_dir", Some(wrong_id));
        assert!(matches!(id_res, Err(LenrekError::Invalid(_))));
        assert_eq!(
            fs::symlink_metadata(&swapped).unwrap().mode() & 0o777,
            0o500,
            "swapped dir must not be chmod'd on identity mismatch"
        );
        assert_eq!(
            fs::read_to_string(swapped.join("precious.txt")).unwrap(),
            "do-not-delete\n"
        );

        // Restore permissions so TempDir cleanup succeeds cleanly.
        fs::set_permissions(&swapped, fs::Permissions::from_mode(0o700)).unwrap();
        fs::set_permissions(&outside_locked, fs::Permissions::from_mode(0o700)).unwrap();
    }

    #[test]
    fn reap_dead_leased_dirs_handles_pid_reuse_creating_crash_active_lock_and_ambiguous_entries() {
        let tmp = TempDir::new().unwrap();
        let base = tmp.path().join("base");
        fs::create_dir(&base).unwrap();
        fs::set_permissions(&base, fs::Permissions::from_mode(0o700)).unwrap();
        let parent = SafeDir::open_root(&base).unwrap();

        // 1. Crashed active lease with CURRENT LIVE PID in its name (PID reuse!) + 0000 subdirs -> MUST reap.
        let pid_reuse_name = format!("work-{}-99", std::process::id());
        let pid_reuse_dir = base.join(&pid_reuse_name);
        fs::create_dir_all(pid_reuse_dir.join("sub")).unwrap();
        fs::write(pid_reuse_dir.join("sub/f"), "x\n").unwrap();
        let pr_meta = fs::symlink_metadata(&pid_reuse_dir).unwrap();
        fs::set_permissions(pid_reuse_dir.join("sub"), fs::Permissions::from_mode(0o000)).unwrap();
        fs::set_permissions(&pid_reuse_dir, fs::Permissions::from_mode(0o000)).unwrap();
        fs::write(
            base.join(lease_file_name(&pid_reuse_name)),
            format!(
                "{LEASE_CREATING_HEADER}active {pid_reuse_name} {} {}\n",
                pr_meta.dev(),
                pr_meta.ino()
            ),
        )
        .unwrap();

        // 2. Live active run holding flock(LOCK_EX) on its lease -> MUST stay untouched.
        let active_name = "tmp-77777-1";
        let active_dir = base.join(active_name);
        fs::create_dir(&active_dir).unwrap();
        fs::write(active_dir.join("live.txt"), "active\n").unwrap();
        let act_meta = fs::symlink_metadata(&active_dir).unwrap();
        let active_lease = base.join(lease_file_name(active_name));
        fs::write(
            &active_lease,
            format!(
                "{LEASE_CREATING_HEADER}active {active_name} {} {}\n",
                act_meta.dev(),
                act_meta.ino()
            ),
        )
        .unwrap();
        let active_lock_fd = openat(
            &parent.fd,
            lease_file_name(active_name),
            OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
            Mode::empty(),
        )
        .unwrap();
        flock(&active_lock_fd, FlockOperation::NonBlockingLockExclusive).unwrap();

        // 3. Creation-time crashes:
        //    3a. PreMkdir (0-byte lease, no target dir) -> lease unlinked.
        let pre_orphan = base.join(lease_file_name("tmp-1-1"));
        fs::write(&pre_orphan, b"").unwrap();
        //    3b. PreMkdir (0-byte lease, target dir exists) -> ambiguous, BOTH untouched.
        let pre_ambig_dir = base.join("tmp-1-2");
        let pre_ambig_lease = base.join(lease_file_name("tmp-1-2"));
        fs::create_dir(&pre_ambig_dir).unwrap();
        fs::write(&pre_ambig_lease, b"").unwrap();
        //    3c. Creating (empty 0700 dir) -> BOTH dir and lease removed.
        let creating_empty_dir = base.join("work-2-1");
        let creating_empty_lease = base.join(lease_file_name("work-2-1"));
        fs::create_dir(&creating_empty_dir).unwrap();
        fs::set_permissions(&creating_empty_dir, fs::Permissions::from_mode(0o700)).unwrap();
        fs::write(&creating_empty_lease, LEASE_CREATING_HEADER).unwrap();
        //    3d. Creating (NON-EMPTY dir) -> ambiguous, BOTH untouched.
        let creating_nonempty_dir = base.join("work-2-2");
        let creating_nonempty_lease = base.join(lease_file_name("work-2-2"));
        fs::create_dir(&creating_nonempty_dir).unwrap();
        fs::set_permissions(&creating_nonempty_dir, fs::Permissions::from_mode(0o700)).unwrap();
        fs::write(creating_nonempty_dir.join("keep.txt"), "keep\n").unwrap();
        fs::write(&creating_nonempty_lease, LEASE_CREATING_HEADER).unwrap();

        // 4. Ambiguous / unknown ownership entries -> MUST remain untouched.
        let unleased_work = base.join("work-manual");
        let unleased_tmp = base.join("tmp-foreign");
        let stage_entry = base.join("stage-999999-1");
        fs::create_dir(&unleased_work).unwrap();
        fs::create_dir(&unleased_tmp).unwrap();
        fs::write(&stage_entry, "stage\n").unwrap();

        let corrupt_dir = base.join("work-corrupt");
        let corrupt_lease = base.join(lease_file_name("work-corrupt"));
        fs::create_dir(&corrupt_dir).unwrap();
        fs::write(&corrupt_lease, "not-a-lenrek-lease\n").unwrap();

        let wrong_ino_dir = base.join("work-wrong-ino");
        let wrong_ino_lease = base.join(lease_file_name("work-wrong-ino"));
        fs::create_dir(&wrong_ino_dir).unwrap();
        fs::write(wrong_ino_dir.join("stay.txt"), "stay\n").unwrap();
        fs::set_permissions(&wrong_ino_dir, fs::Permissions::from_mode(0o500)).unwrap();
        let wi_meta = fs::symlink_metadata(&wrong_ino_dir).unwrap();
        fs::write(
            &wrong_ino_lease,
            format!(
                "{LEASE_CREATING_HEADER}active work-wrong-ino {} {}\n",
                wi_meta.dev(),
                wi_meta.ino().wrapping_add(1)
            ),
        )
        .unwrap();

        reap_dead_leased_dirs_in(&parent.fd);

        // Reaped:
        assert!(
            !pid_reuse_dir.exists(),
            "PID-reused crashed dir must be reaped"
        );
        assert!(!base.join(lease_file_name(&pid_reuse_name)).exists());
        assert!(
            !pre_orphan.exists(),
            "orphan PreMkdir lease must be unlinked"
        );
        assert!(
            !creating_empty_dir.exists(),
            "empty Creating dir must be reaped"
        );
        assert!(!creating_empty_lease.exists());

        // Preserved (active or ambiguous):
        assert_eq!(
            fs::read_to_string(active_dir.join("live.txt")).unwrap(),
            "active\n"
        );
        assert!(active_lease.exists());
        assert!(pre_ambig_dir.exists() && pre_ambig_lease.exists());
        assert_eq!(
            fs::read_to_string(creating_nonempty_dir.join("keep.txt")).unwrap(),
            "keep\n"
        );
        assert!(creating_nonempty_lease.exists());
        assert!(unleased_work.exists());
        assert!(unleased_tmp.exists());
        assert!(stage_entry.exists());
        assert!(corrupt_dir.exists() && corrupt_lease.exists());
        assert_eq!(
            fs::symlink_metadata(&wrong_ino_dir).unwrap().mode() & 0o777,
            0o500
        );
        assert_eq!(
            fs::read_to_string(wrong_ino_dir.join("stay.txt")).unwrap(),
            "stay\n"
        );

        // Once active lock is released, subsequent reap cleans up `active_dir` + lease.
        // Unlock explicitly before drop so concurrent test forks cannot retain the open file description lock.
        flock(&active_lock_fd, FlockOperation::Unlock).unwrap();
        drop(active_lock_fd);
        reap_dead_leased_dirs_in(&parent.fd);
        assert!(!active_dir.exists());
        assert!(!active_lease.exists());

        fs::set_permissions(&wrong_ino_dir, fs::Permissions::from_mode(0o700)).unwrap();
    }

    #[test]
    fn leaf_kind_and_create_file_excl_nofollow_protect_symlinks_and_cleanup_on_fsync_fault() {
        let tmp = TempDir::new().unwrap();
        let ws = tmp.path().join("ws");
        let outside = tmp.path().join("outside");
        fs::create_dir_all(ws.join("sub")).unwrap();
        fs::create_dir_all(&outside).unwrap();
        let dir = SafeDir::open_root(&ws).unwrap();

        // 1. leaf_kind_nofollow classifies absent, regular, symlink (live & dangling), and dir.
        assert_eq!(dir.leaf_kind_nofollow("missing.toml").unwrap(), None);
        fs::write(ws.join("reg.toml"), "ok\n").unwrap();
        assert_eq!(
            dir.leaf_kind_nofollow("reg.toml").unwrap(),
            Some(LeafKind::RegularFile)
        );
        let live_target = outside.join("live.txt");
        fs::write(&live_target, "untouched\n").unwrap();
        symlink(&live_target, ws.join("live_sym")).unwrap();
        assert_eq!(
            dir.leaf_kind_nofollow("live_sym").unwrap(),
            Some(LeafKind::Symlink)
        );
        let dangling_target = outside.join("dangling_target.txt");
        symlink(&dangling_target, ws.join("dangling_sym")).unwrap();
        assert_eq!(
            dir.leaf_kind_nofollow("dangling_sym").unwrap(),
            Some(LeafKind::Symlink)
        );
        assert_eq!(
            dir.leaf_kind_nofollow("sub").unwrap(),
            Some(LeafKind::Other)
        );

        // Symlink parent directory must be refused by open_parent (RESOLVE_NO_SYMLINKS).
        symlink(&outside, ws.join("symdir")).unwrap();
        assert!(dir.leaf_kind_nofollow("symdir/foo").is_err());

        // 2. create_file_excl_nofollow refuses existing regular file and symlinks without touching targets.
        assert!(
            dir.create_file_excl_nofollow("reg.toml", b"overwrite\n", 0o644)
                .is_err()
        );
        assert_eq!(fs::read_to_string(ws.join("reg.toml")).unwrap(), "ok\n");

        assert!(
            dir.create_file_excl_nofollow("live_sym", b"pwn\n", 0o644)
                .is_err()
        );
        assert_eq!(fs::read_to_string(&live_target).unwrap(), "untouched\n");

        assert!(
            dir.create_file_excl_nofollow("dangling_sym", b"pwn\n", 0o644)
                .is_err()
        );
        assert!(
            !dangling_target.exists(),
            "dangling symlink target must never be created"
        );

        // 3. Injected file-fsync failure unlinks partial file so no stray starter remains.
        let guard_fault = fsync_fault::arm("create_file_excl:lenrek.toml", 1);
        let err = dir
            .create_file_excl_nofollow("lenrek.toml", b"starter\n", 0o644)
            .unwrap_err();
        drop(guard_fault);
        assert!(matches!(err, LenrekError::Io(_)));
        assert!(
            !ws.join("lenrek.toml").exists(),
            "partial file must be unlinked on write/fsync failure"
        );

        // 4. Clean creation succeeds and syncs file before parent directory.
        let guard_ok = fsync_fault::arm("__none__", 0);
        dir.create_file_excl_nofollow("lenrek.toml", b"starter\n", 0o644)
            .unwrap();
        let log = fsync_fault::take_log();
        drop(guard_ok);
        assert_eq!(
            fs::read_to_string(ws.join("lenrek.toml")).unwrap(),
            "starter\n"
        );
        let pos_file = log
            .iter()
            .position(|x| x == "create_file_excl:lenrek.toml")
            .expect("missing file fsync");
        let pos_dir = log
            .iter()
            .position(|x| x == "create_file_excl_dir:lenrek.toml")
            .expect("missing dir fsync");
        assert!(pos_file < pos_dir);
    }

    #[test]
    fn p2_h9a_raw_cstr_remove_tree_and_reaper_handle_non_utf8_entries() {
        use std::ffi::OsStr;
        use std::os::unix::ffi::OsStrExt;

        let tmp = TempDir::new().unwrap();
        let base = tmp.path().join("base");
        let outside = tmp.path().join("outside");
        fs::create_dir_all(&base).unwrap();
        fs::create_dir_all(&outside).unwrap();
        fs::set_permissions(&base, fs::Permissions::from_mode(0o700)).unwrap();

        let canary = outside.join("canary.txt");
        fs::write(&canary, "outside-canary\n").unwrap();
        fs::set_permissions(&canary, fs::Permissions::from_mode(0o600)).unwrap();
        let canary_m0 = fs::symlink_metadata(&canary).unwrap();

        // 1. remove_tree_force_in removes 0000 tree with non-UTF-8 file, subdir, and symlink.
        let tree = base.join("nonutf8_tree");
        let locked = tree.join("locked");
        let bad_dir = locked.join(OsStr::from_bytes(b"dir_\xfe"));
        let bad_file = locked.join(OsStr::from_bytes(b"bad_\xff"));
        let bad_nested_file = bad_dir.join(OsStr::from_bytes(b"inner_\xfc"));
        let bad_sym = locked.join(OsStr::from_bytes(b"sym_\xfd"));
        fs::create_dir_all(&bad_dir).unwrap();
        fs::write(&bad_file, "raw-file\n").unwrap();
        fs::write(&bad_nested_file, "raw-nested\n").unwrap();
        symlink(&canary, &bad_sym).unwrap();
        fs::set_permissions(&bad_file, fs::Permissions::from_mode(0o000)).unwrap();
        fs::set_permissions(&bad_nested_file, fs::Permissions::from_mode(0o000)).unwrap();
        fs::set_permissions(&bad_dir, fs::Permissions::from_mode(0o000)).unwrap();
        fs::set_permissions(&locked, fs::Permissions::from_mode(0o000)).unwrap();
        fs::set_permissions(&tree, fs::Permissions::from_mode(0o000)).unwrap();

        let parent = SafeDir::open_root(&base).unwrap();
        let tree_meta = fs::symlink_metadata(&tree).unwrap();
        remove_tree_force_in(
            &parent.fd,
            "nonutf8_tree",
            Some((tree_meta.dev(), tree_meta.ino())),
        )
        .unwrap();
        assert!(!tree.exists(), "non-UTF-8 0000 tree must be fully removed");
        let canary_m1 = fs::symlink_metadata(&canary).unwrap();
        assert_eq!(canary_m1.ino(), canary_m0.ino());
        assert_eq!(canary_m1.mode() & 0o777, 0o600);
        assert_eq!(fs::read_to_string(&canary).unwrap(), "outside-canary\n");

        // 2. reap_dead_leased_dirs_in tolerates non-UTF-8 sibling & preserves Creating dir with non-UTF-8 child.
        let stray_nonutf8 = base.join(OsStr::from_bytes(b"\xff"));
        fs::write(&stray_nonutf8, "stray\n").unwrap();

        let dead_name = "work-1-77";
        let dead_dir = base.join(dead_name);
        fs::create_dir_all(dead_dir.join(OsStr::from_bytes(b"sub_\xfe"))).unwrap();
        fs::write(
            dead_dir.join(OsStr::from_bytes(b"sub_\xfe/f_\xff")),
            "junk\n",
        )
        .unwrap();
        let dead_meta = fs::symlink_metadata(&dead_dir).unwrap();
        fs::set_permissions(
            dead_dir.join(OsStr::from_bytes(b"sub_\xfe")),
            fs::Permissions::from_mode(0o000),
        )
        .unwrap();
        fs::write(
            base.join(lease_file_name(dead_name)),
            format!(
                "{LEASE_CREATING_HEADER}active {dead_name} {} {}\n",
                dead_meta.dev(),
                dead_meta.ino()
            ),
        )
        .unwrap();

        let creating_name = "work-2-88";
        let creating_dir = base.join(creating_name);
        let creating_lease = base.join(lease_file_name(creating_name));
        fs::create_dir(&creating_dir).unwrap();
        fs::set_permissions(&creating_dir, fs::Permissions::from_mode(0o700)).unwrap();
        let creating_child = creating_dir.join(OsStr::from_bytes(b"keep_\xfe"));
        fs::write(&creating_child, "keep\n").unwrap();
        fs::write(&creating_lease, LEASE_CREATING_HEADER).unwrap();

        // read_dir_names fails on non-UTF-8, whereas read_dir_raw succeeds (each on a fresh dir fd at offset 0).
        let fd_names = parent.dup_fd().unwrap();
        assert!(matches!(
            read_dir_names(&fd_names),
            Err(LenrekError::Invalid(ref m)) if m == "non-UTF-8 filename"
        ));
        let fd_raw = parent.dup_fd().unwrap();
        let raw_entries = read_dir_raw(&fd_raw).unwrap();
        assert!(raw_entries.iter().any(|c| c.as_bytes() == b"\xff"));

        reap_dead_leased_dirs_in(&parent.fd);

        assert!(
            !dead_dir.exists(),
            "dead work-* must be reaped despite non-UTF-8 sibling"
        );
        assert!(!base.join(lease_file_name(dead_name)).exists());
        assert!(
            stray_nonutf8.exists(),
            "non-UTF-8 sibling must remain untouched"
        );
        assert!(
            creating_dir.exists() && creating_lease.exists() && creating_child.exists(),
            "Creating dir with non-UTF-8 entry must be treated as non-empty and preserved"
        );
    }

    #[test]
    fn p2_h9b_safe_dir_and_remove_tree_support_paths_over_path_max() {
        let tmp = TempDir::new().unwrap();
        let ws = tmp.path().join("ws");
        fs::create_dir_all(&ws).unwrap();
        let dir = SafeDir::open_root(&ws).unwrap();

        // Build 27 x 200 B segments (> 5400 B relative path, well above Linux PATH_MAX = 4096).
        let segs: Vec<String> = (0..27)
            .map(|i| format!("d{i:02}_{}", "a".repeat(196)))
            .collect();
        let deep_dir_rel = segs.join("/");
        let deep_file_rel = format!("{deep_dir_rel}/leaf.txt");
        let deep_missing_leaf = format!("{deep_dir_rel}/missing.txt");
        let deep_missing_mid = format!("{}/nope/leaf.txt", segs[..20].join("/"));
        let deep_sym_leaf = format!("{deep_dir_rel}/sym_leaf");
        let deep_sym_dir = format!("{deep_dir_rel}/sym_dir");
        let deep_sym_mid = format!("{deep_sym_dir}/child.txt");
        assert!(deep_dir_rel.len() >= 5200);
        assert!(deep_file_rel.len() >= 5200);

        // Create nested tree using SafeDir::open_parent_create (O(1)-FD segment-by-segment).
        let (pfd, leaf) = dir.open_parent_create(&deep_file_rel).unwrap();
        assert_eq!(leaf, "leaf.txt");
        let f = openat(
            &pfd,
            &leaf,
            OFlags::WRONLY | OFlags::CREATE | OFlags::EXCL | OFlags::NOFOLLOW | OFlags::CLOEXEC,
            Mode::from_bits_truncate(0o644),
        )
        .unwrap();
        write_all_fd(&f, b"deep-payload\n").unwrap();
        drop(f);
        symlinkat("leaf.txt", &pfd, "sym_leaf").unwrap();
        symlinkat(".", &pfd, "sym_dir").unwrap();
        drop(pfd);

        // Exercise open_dir_segments_in directly (empty + deep + symlink refusal + invalid segment).
        let empty_c: [CString; 0] = [];
        let _root_dup =
            open_dir_segments_in(&dir.fd, &empty_c, dir.root_dev, ResolveFlags::BENEATH).unwrap();
        let deep_c: Vec<CString> = segs
            .iter()
            .map(|s| CString::new(s.as_str()).unwrap())
            .collect();
        let _deep_fd = open_dir_segments_in(
            &dir.fd,
            &deep_c,
            dir.root_dev,
            ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS,
        )
        .unwrap();
        let mut sym_c = deep_c.clone();
        sym_c.push(CString::new("sym_dir").unwrap());
        assert!(matches!(
            open_dir_segments_in(
                &dir.fd,
                &sym_c,
                dir.root_dev,
                ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS,
            ),
            Err(LenrekError::Invalid(ref m)) if m.contains("symlink refused")
        ));
        let bad_c = [CString::new("..").unwrap()];
        assert!(matches!(
            open_dir_segments_in(&dir.fd, &bad_c, dir.root_dev, ResolveFlags::BENEATH),
            Err(LenrekError::Invalid(_))
        ));

        // SafeDir::open_subdir, open_subdir_opt, open_parent, open_file_ro, read_file_bytes, read_file_bytes_opt.
        let sub = dir.open_subdir(&deep_dir_rel).unwrap();
        assert_eq!(sub.read_file_bytes("leaf.txt").unwrap(), b"deep-payload\n");
        assert!(dir.open_subdir_opt(&deep_dir_rel).unwrap().is_some());
        assert!(dir.open_subdir_opt(&deep_missing_leaf).unwrap().is_none());
        assert!(dir.open_subdir_opt(&deep_missing_mid).unwrap().is_none());
        assert!(dir.open_subdir_opt(&deep_file_rel).unwrap().is_none());
        assert!(dir.open_subdir_opt(&deep_sym_dir).unwrap().is_none());

        let (pfd2, leaf2) = dir.open_parent(&deep_file_rel).unwrap();
        assert_eq!(leaf2, "leaf.txt");
        drop(pfd2);

        let (_ffd, fst) = dir.open_file_ro(&deep_file_rel).unwrap();
        assert_eq!(fst.st_size as usize, b"deep-payload\n".len());
        assert_eq!(
            dir.read_file_bytes(&deep_file_rel).unwrap(),
            b"deep-payload\n"
        );
        assert_eq!(
            dir.read_file_bytes_opt(&deep_file_rel).unwrap(),
            Some(b"deep-payload\n".to_vec())
        );
        assert_eq!(dir.read_file_bytes_opt(&deep_missing_leaf).unwrap(), None);
        assert_eq!(dir.read_file_bytes_opt(&deep_missing_mid).unwrap(), None);
        assert!(matches!(
            dir.read_file_bytes_opt(&deep_sym_leaf),
            Err(LenrekError::Tampered(ref m)) if m.contains("symlink refused")
        ));
        assert!(matches!(
            dir.read_file_bytes_opt(&deep_sym_mid),
            Err(LenrekError::Tampered(ref m)) if m.contains("symlink refused")
        ));
        assert!(matches!(
            dir.read_file_bytes_opt(&deep_dir_rel),
            Err(LenrekError::Tampered(ref m)) if m.contains("not regular file")
        ));

        // SafeDir::scan_tree sees the >= 5200 B file and symlinks cleanly.
        let scanned = dir.scan_tree(&LawConfig::default()).unwrap();
        assert!(matches!(
            scanned.get(&deep_file_rel),
            Some(Entry::File { exec: false, .. })
        ));
        assert_eq!(
            scanned.get(&deep_sym_leaf),
            Some(&Entry::Symlink {
                target: "leaf.txt".into()
            })
        );

        // Lock down the deepest dir to 0000 and remove the entire >= 5200 B tree via remove_tree_force_in.
        let deep_sub = dir.open_subdir(&deep_dir_rel).unwrap();
        fchmod(&deep_sub.fd, Mode::from_bits_truncate(0o000)).unwrap();
        drop(deep_sub);

        let parent = SafeDir::open_root(tmp.path()).unwrap();
        let ws_meta = fs::symlink_metadata(&ws).unwrap();
        remove_tree_force_in(&parent.fd, "ws", Some((ws_meta.dev(), ws_meta.ino()))).unwrap();
        assert!(
            !ws.exists(),
            ">= 5200 B 0000 tree must be completely removed"
        );
    }

    #[test]
    fn p2_m6_reap_stage_files_in_strict_match_and_never_removes_dirs() {
        use std::ffi::OsStr;
        use std::os::unix::ffi::OsStrExt;

        // Pattern validation unit checks.
        for good in ["stage-1-1", "stage-0-0", "stage-999999-42"] {
            assert!(is_strict_stage_name(good), "should accept `{good}`");
        }
        for bad in [
            "",
            "stage-",
            "stage-foo",
            "stage-1",
            "stage-1-",
            "stage--1",
            "stage-1-2-3",
            "stage-+1-2",
            "stage-1-+2",
            "stage-1-foo",
            "stage-foo-1",
            "work-1-1",
            "tmp-1-1",
            ".stage-1-1.lock",
        ] {
            assert!(!is_strict_stage_name(bad), "should reject `{bad}`");
        }

        let tmp = TempDir::new().unwrap();
        let tmp_dir_path = tmp.path().join("tmp");
        let outside = tmp.path().join("outside");
        fs::create_dir_all(&tmp_dir_path).unwrap();
        fs::create_dir_all(&outside).unwrap();
        let canary = outside.join("canary.txt");
        fs::write(&canary, "untouched\n").unwrap();

        // Entries that MUST be reaped (strict `stage-<digits>-<digits>` regular files & symlinks).
        let reap_pid1_file = tmp_dir_path.join("stage-1-1");
        let reap_self_file = tmp_dir_path.join(format!("stage-{}-42", std::process::id()));
        let reap_live_sym = tmp_dir_path.join("stage-1-9");
        let reap_dangling_sym = tmp_dir_path.join("stage-1-10");
        fs::write(&reap_pid1_file, "orphan1\n").unwrap();
        fs::write(&reap_self_file, "orphan2\n").unwrap();
        symlink(&canary, &reap_live_sym).unwrap();
        symlink("/nonexistent/dangling", &reap_dangling_sym).unwrap();

        // Entries that MUST NEVER be touched.
        let keep_stage_dir = tmp_dir_path.join("stage-1-2");
        fs::create_dir(&keep_stage_dir).unwrap();
        fs::write(keep_stage_dir.join("sentinel.txt"), "keep-dir\n").unwrap();
        let keep_stage_foo_dir = tmp_dir_path.join("stage-foo");
        fs::create_dir(&keep_stage_foo_dir).unwrap();
        fs::write(keep_stage_foo_dir.join("sentinel.txt"), "keep-foo-dir\n").unwrap();
        let keep_stage_1 = tmp_dir_path.join("stage-1");
        let keep_stage_123 = tmp_dir_path.join("stage-1-2-3");
        let keep_stage_trail = tmp_dir_path.join("stage-1-");
        let keep_stage_lead = tmp_dir_path.join("stage--1");
        let keep_work = tmp_dir_path.join("work-1-1");
        let keep_nonutf8 = tmp_dir_path.join(OsStr::from_bytes(b"stage-\xff"));
        for (p, content) in [
            (&keep_stage_1, "s1\n"),
            (&keep_stage_123, "s123\n"),
            (&keep_stage_trail, "st\n"),
            (&keep_stage_lead, "sl\n"),
            (&keep_work, "wk\n"),
            (&keep_nonutf8, "nu\n"),
        ] {
            fs::write(p, content).unwrap();
        }

        let safe_tmp = SafeDir::open_root(&tmp_dir_path).unwrap();
        reap_stage_files_in(&safe_tmp);

        assert!(!reap_pid1_file.exists());
        assert!(!reap_self_file.exists());
        assert!(fs::symlink_metadata(&reap_live_sym).is_err());
        assert!(fs::symlink_metadata(&reap_dangling_sym).is_err());
        assert_eq!(fs::read_to_string(&canary).unwrap(), "untouched\n");

        assert!(keep_stage_dir.is_dir());
        assert_eq!(
            fs::read_to_string(keep_stage_dir.join("sentinel.txt")).unwrap(),
            "keep-dir\n"
        );
        assert!(keep_stage_foo_dir.is_dir());
        assert_eq!(
            fs::read_to_string(keep_stage_foo_dir.join("sentinel.txt")).unwrap(),
            "keep-foo-dir\n"
        );
        assert_eq!(fs::read_to_string(&keep_stage_1).unwrap(), "s1\n");
        assert_eq!(fs::read_to_string(&keep_stage_123).unwrap(), "s123\n");
        assert_eq!(fs::read_to_string(&keep_stage_trail).unwrap(), "st\n");
        assert_eq!(fs::read_to_string(&keep_stage_lead).unwrap(), "sl\n");
        assert_eq!(fs::read_to_string(&keep_work).unwrap(), "wk\n");
        assert_eq!(fs::read_to_string(&keep_nonutf8).unwrap(), "nu\n");

        // Also test literal `stage-foo` regular file is never removed.
        fs::remove_dir_all(&keep_stage_foo_dir).unwrap();
        fs::write(&keep_stage_foo_dir, "keep-foo-file\n").unwrap();
        reap_stage_files_in(&safe_tmp);
        assert_eq!(
            fs::read_to_string(&keep_stage_foo_dir).unwrap(),
            "keep-foo-file\n"
        );
    }

    #[test]
    fn p2_l8_parse_lease_file_exact_prefixes_and_malformed_rejection() {
        for (name, dev, ino) in [
            ("work-12345-67", 2049u64, 987654321u64),
            ("tmp-0-0", 0u64, u64::MAX),
        ] {
            let full = format!("{LEASE_CREATING_HEADER}active {name} {dev} {ino}\n");
            for cut in 0..=full.len() {
                let prefix = &full.as_bytes()[..cut];
                let got = parse_lease_file(prefix);
                let expected = if cut < LEASE_CREATING_HEADER.len() {
                    LeaseState::PreMkdir
                } else if cut < full.len() {
                    LeaseState::Creating
                } else {
                    LeaseState::Active { name, dev, ino }
                };
                assert_eq!(
                    got,
                    expected,
                    "prefix cut={cut} ({:?}) for `{full:?}`",
                    &full[..cut]
                );
            }
        }

        // Non-UTF-8 and bad headers.
        assert_eq!(parse_lease_file(b"\xff"), LeaseState::Ambiguous);
        assert_eq!(
            parse_lease_file(b"not-lenrek-lease\n"),
            LeaseState::Ambiguous
        );

        // Comprehensive malformed suffixes after valid LEASE_CREATING_HEADER.
        let malformed = [
            "active foo 1 2\ngarbage",
            "active foo 1 2\ngarbage\n",
            "active foo 1 2\n\n",
            "active_bad",
            "activex",
            "actx",
            "active foo bar",
            "active foo +1",
            "active foo -1",
            "active foo 18446744073709551616",
            "active foo 1 bar",
            "active foo 1 +2",
            "active foo 1 -2",
            "active foo 1 18446744073709551616",
            "active a 1 2 extra",
            "active a 1 2 ",
            "active  a",
            "active  ",
            "active a  1",
            "active a 1  2",
            "active .",
            "active ..",
            "active ../x 1",
            "active a/b 1 2",
            "active a\0b 1 2",
            "active \r",
            "active \t",
            "active .\r",
            "active foo\r",
            "active foo\t1",
            "active foo\t1\t2",
            "active foo\r 1 2\n",
            "active foo\tbar 1 2\n",
            "active .foo",
            "active .foo 1 2\n",
            "active foo +1 2\n",
            "active foo 1 +2\n",
            "active foo -1 2\n",
            "active foo 1 2 \n",
            "active foo 1 2 extra\n",
            "active ../x 1 2\n",
            "active foo 18446744073709551616 2\n",
            "active foo 1 18446744073709551616\n",
            "active foo 1 2\r\n",
            "active foo 1 2\r",
            "other",
        ];
        for bad in malformed {
            let full = format!("{LEASE_CREATING_HEADER}{bad}");
            assert_eq!(
                parse_lease_file(full.as_bytes()),
                LeaseState::Ambiguous,
                "malformed lease suffix `{bad:?}` must be Ambiguous"
            );
        }
    }

    #[test]
    fn p3_m1_limited_readers_enforce_caps_and_zero_alloc_on_sparse() {
        let tmp = TempDir::new().unwrap();
        let ws = tmp.path().join("ws");
        fs::create_dir_all(&ws).unwrap();
        let dir = SafeDir::open_root(&ws).unwrap();

        // Exact boundary (== limit) vs limit + 1 for both limited readers.
        let exact = vec![b'x'; MAX_HEAD_BYTES];
        let over = vec![b'x'; MAX_HEAD_BYTES + 1];
        fs::write(ws.join("exact"), &exact).unwrap();
        fs::write(ws.join("over"), &over).unwrap();

        assert_eq!(
            dir.read_file_bytes_limited("exact", MAX_HEAD_BYTES)
                .unwrap(),
            exact
        );
        assert_eq!(
            dir.read_file_bytes_opt_limited("exact", MAX_HEAD_BYTES)
                .unwrap(),
            Some(exact)
        );
        assert!(matches!(
            dir.read_file_bytes_limited("over", MAX_HEAD_BYTES),
            Err(LenrekError::Invalid(ref m)) if m.contains("exceeds 256-byte limit")
        ));
        assert!(matches!(
            dir.read_file_bytes_opt_limited("over", MAX_HEAD_BYTES),
            Err(LenrekError::Tampered(ref m)) if m.contains("exceeds 256-byte limit")
        ));
        assert_eq!(
            dir.read_file_bytes_opt_limited("missing", MAX_HEAD_BYTES)
                .unwrap(),
            None
        );

        // Symlink and directory rejected cleanly as Tampered by opt_limited.
        symlink("exact", ws.join("sym")).unwrap();
        fs::create_dir(ws.join("sub")).unwrap();
        assert!(matches!(
            dir.read_file_bytes_opt_limited("sym", MAX_HEAD_BYTES),
            Err(LenrekError::Tampered(ref m)) if m.contains("symlink refused")
        ));
        assert!(matches!(
            dir.read_file_bytes_opt_limited("sub", MAX_HEAD_BYTES),
            Err(LenrekError::Tampered(ref m)) if m.contains("not regular file")
        ));

        // 1 TiB sparse file (within ext4's 16 TiB max file size, >> RAM) must fail immediately
        // with zero allocation (never OOM/SIGABRT).
        let sparse_len: u64 = 1u64 << 40;
        let sparse_file = fs::File::create(ws.join("sparse_1t")).unwrap();
        sparse_file.set_len(sparse_len).unwrap();
        drop(sparse_file);

        assert!(matches!(
            dir.read_file_bytes_limited("sparse_1t", MAX_CONFIG_BYTES),
            Err(LenrekError::Invalid(ref m)) if m.contains("exceeds 1048576-byte limit")
        ));
        assert!(matches!(
            dir.read_file_bytes_opt_limited("sparse_1t", MAX_METADATA_JSON_BYTES),
            Err(LenrekError::Tampered(ref m)) if m.contains("exceeds 16777216-byte limit")
        ));
        let (capped_bytes, capped_sz) = dir.read_file_capped("sparse_1t", 64 * 1024).unwrap();
        assert!(capped_bytes.is_none());
        assert_eq!(capped_sz, sparse_len);
    }

    #[test]
    fn p3_m5_open_parent_opt_and_phase1_rmdir_retry_and_eacces() {
        use std::path::PathBuf;

        struct RestorePerm(PathBuf);
        impl Drop for RestorePerm {
            fn drop(&mut self) {
                let _ = fs::set_permissions(&self.0, fs::Permissions::from_mode(0o700));
            }
        }

        let tmp = TempDir::new().unwrap();
        let ws = tmp.path().join("ws");
        let cas = tmp.path().join("cas");
        let stage = tmp.path().join("stage");
        fs::create_dir_all(ws.join("a/b/c")).unwrap();
        fs::create_dir_all(&cas).unwrap();
        fs::create_dir_all(&stage).unwrap();
        fs::write(ws.join("a/b/c/file.txt"), "gone\n").unwrap();
        fs::write(ws.join("plain"), "x\n").unwrap();
        symlink("a", ws.join("sym_a")).unwrap();

        let ws_dir = SafeDir::open_root(&ws).unwrap();
        let cas_dir = SafeDir::open_root(&cas).unwrap();
        let stage_dir = SafeDir::open_root(&stage).unwrap();

        // 1. open_parent_opt maps NOENT, NOTDIR, and LOOP to Ok(None), while propagating EACCES.
        assert!(ws_dir.open_parent_opt("missing/child").unwrap().is_none());
        assert!(ws_dir.open_parent_opt("plain/child").unwrap().is_none());
        assert!(ws_dir.open_parent_opt("sym_a/child").unwrap().is_none());

        let locked = ws.join("locked");
        fs::create_dir_all(locked.join("sub")).unwrap();
        fs::write(locked.join("sub/f.txt"), "hi\n").unwrap();
        fs::set_permissions(&locked, fs::Permissions::from_mode(0o000)).unwrap();
        let _restore_locked = RestorePerm(locked.clone());
        assert!(matches!(
            ws_dir.open_parent_opt("locked/sub/f.txt"),
            Err(LenrekError::Io(_))
        ));

        // 2. preflight_delta_disk propagates EACCES (0000 parent/ancestor AND 0444 non-searchable statat).
        let dummy_entry = Entry::File {
            sha256: crate::kernel::hash_blob(b"hi\n"),
            exec: false,
        };
        assert!(matches!(
            preflight_delta_disk(
                &ws_dir,
                &[DeltaEntry {
                    path: "locked/sub/new.txt".into(),
                    old: None,
                    new: Some(dummy_entry.clone()),
                }],
                None,
            ),
            Err(LenrekError::Io(_))
        ));
        let noexec = ws.join("noexec");
        fs::create_dir(&noexec).unwrap();
        fs::set_permissions(&noexec, fs::Permissions::from_mode(0o444)).unwrap();
        let _restore_noexec = RestorePerm(noexec.clone());
        assert!(matches!(
            preflight_delta_disk(
                &ws_dir,
                &[DeltaEntry {
                    path: "noexec/new.txt".into(),
                    old: None,
                    new: Some(dummy_entry.clone()),
                }],
                None,
            ),
            Err(LenrekError::Io(_))
        ));

        // 3. apply_delta_disk Phase 1 propagates EACCES on 0000 parent instead of silently skipping.
        assert!(matches!(
            apply_delta_disk(
                &ws_dir,
                &cas_dir,
                &stage_dir,
                &[DeltaEntry {
                    path: "locked/sub/f.txt".into(),
                    old: Some(dummy_entry.clone()),
                    new: None,
                }],
                None,
                None,
                UnignoredPutMode::PreserveIfMatchingOrRestore,
            ),
            Err(LenrekError::Io(_))
        ));

        // 4. fsync_fault("apply_delta:rmdir", 2): retry MUST still prune remaining ancestors (`a/b`, `a`)
        //    and fsync them even though leaf parent `a/b/c` was already removed on attempt 1!
        let del = [DeltaEntry {
            path: "a/b/c/file.txt".into(),
            old: Some(dummy_entry),
            new: None,
        }];
        let guard = fsync_fault::arm("apply_delta:rmdir", 2);
        let e1 = apply_delta_disk(
            &ws_dir,
            &cas_dir,
            &stage_dir,
            &del,
            None,
            None,
            UnignoredPutMode::PreserveIfMatchingOrRestore,
        )
        .unwrap_err();
        assert!(matches!(e1, LenrekError::Io(ref m) if m.contains("apply_delta:rmdir")));
        assert!(!ws.join("a/b/c").exists(), "a/b/c removed on attempt 1");
        assert!(ws.join("a/b").is_dir(), "a/b remains pending after fault 1");
        assert!(ws.join("a").is_dir(), "a remains pending after fault 1");

        // Attempt 2: even though `a/b/c` is already gone, `parents_to_prune` is populated
        // unconditionally, so `a/b/c` ENOENT still invokes `apply_delta:rmdir` and hits fault 2!
        let e2 = apply_delta_disk(
            &ws_dir,
            &cas_dir,
            &stage_dir,
            &del,
            None,
            None,
            UnignoredPutMode::PreserveIfMatchingOrRestore,
        )
        .unwrap_err();
        assert!(matches!(e2, LenrekError::Io(ref m) if m.contains("apply_delta:rmdir")));
        assert!(ws.join("a/b").is_dir());
        assert!(ws.join("a").is_dir());
        drop(guard);

        // Attempt 3: fault cleared -> all ancestors pruned AND fsynced.
        let guard_log = fsync_fault::arm("__none__", 0);
        apply_delta_disk(
            &ws_dir,
            &cas_dir,
            &stage_dir,
            &del,
            None,
            None,
            UnignoredPutMode::PreserveIfMatchingOrRestore,
        )
        .unwrap();
        let log = fsync_fault::take_log();
        drop(guard_log);

        assert!(!ws.join("a").exists(), "all empty ancestors must be pruned");
        assert_eq!(
            log.iter()
                .filter(|x| x.as_str() == "apply_delta:rmdir")
                .count(),
            3,
            "expected rmdir fsync for a/b/c, a/b, and a; log={log:?}"
        );
    }

    #[test]
    fn p3_m13_atomic_tmp_collision_retry_and_reaper() {
        use std::ffi::OsStr;
        use std::os::unix::ffi::OsStrExt;

        let pid = std::process::id();
        let tmp = TempDir::new().unwrap();
        let dir_p = tmp.path().join("dir");
        let objs_p = tmp.path().join("objs");
        let src_p = tmp.path().join("src");
        let dst_p = tmp.path().join("dst");
        let outside_p = tmp.path().join("outside");
        for d in [&dir_p, &objs_p, &src_p, &dst_p, &outside_p] {
            fs::create_dir_all(d).unwrap();
        }
        let canary = outside_p.join("canary.txt");
        fs::write(&canary, "untouched\n").unwrap();

        let dir = SafeDir::open_root(&dir_p).unwrap();
        let objs = SafeDir::open_root(&objs_p).unwrap();
        let src = SafeDir::open_root(&src_p).unwrap();
        let dst = SafeDir::open_root(&dst_p).unwrap();

        let occupy_prefix = |base: &Path, prefix: &str, start: u64, count: u64| {
            for s in start..(start + count) {
                let p = base.join(format!("{prefix}.{pid}.{s}"));
                match s % 3 {
                    0 => fs::write(&p, "keep-file").unwrap(),
                    1 => symlink(&canary, &p).unwrap(),
                    _ => {
                        fs::create_dir(&p).unwrap();
                        fs::write(p.join("keep"), "keep-dir").unwrap();
                    }
                }
            }
        };
        let assert_prefix_intact = |base: &Path, prefix: &str, start: u64, count: u64| {
            for s in start..(start + count) {
                let p = base.join(format!("{prefix}.{pid}.{s}"));
                let meta = fs::symlink_metadata(&p).unwrap();
                match s % 3 {
                    0 => assert_eq!(fs::read_to_string(&p).unwrap(), "keep-file"),
                    1 => assert!(meta.file_type().is_symlink()),
                    _ => assert_eq!(fs::read_to_string(p.join("keep")).unwrap(), "keep-dir"),
                }
            }
        };

        // 1. write_atomic_fsync dodges 64 colliding `.lenrek.tmp.<pid>.<seq>` entries.
        let s1 = peek_tmp_seq();
        occupy_prefix(&dir_p, ".lenrek.tmp", s1, 64);
        write_atomic_fsync(&dir.fd, "target.txt", b"atomic-ok\n", 0o644).unwrap();
        assert!(peek_tmp_seq() > s1 + 64);
        assert_eq!(
            fs::read_to_string(dir_p.join("target.txt")).unwrap(),
            "atomic-ok\n"
        );
        assert_prefix_intact(&dir_p, ".lenrek.tmp", s1, 64);

        // 2. store_blob_streaming dodges 64 colliding `.lenrek.tmp.<pid>.<seq>` entries.
        let payload = b"stream-blob\n";
        let sha = crate::kernel::hash_blob(payload);
        fs::write(src_p.join("a.txt"), payload).unwrap();
        let s2 = peek_tmp_seq();
        occupy_prefix(&objs_p, ".lenrek.tmp", s2, 64);
        store_blob_streaming(&objs, &src, "a.txt", &sha).unwrap();
        assert!(peek_tmp_seq() > s2 + 64);
        assert_eq!(fs::read(objs_p.join(&sha)).unwrap(), payload);
        assert_prefix_intact(&objs_p, ".lenrek.tmp", s2, 64);

        // 3. materialize_tree dodges 64 colliding `.lenrek.tmp.*` AND `.lenrek.sym.*` entries.
        let s3 = peek_tmp_seq();
        occupy_prefix(&dst_p, ".lenrek.tmp", s3, 64);
        occupy_prefix(&dst_p, ".lenrek.sym", s3, 128);
        let mut tree = Tree::new();
        tree.insert(
            "a.txt".into(),
            Entry::File {
                sha256: sha.clone(),
                exec: false,
            },
        );
        tree.insert(
            "link_a".into(),
            Entry::Symlink {
                target: "a.txt".into(),
            },
        );
        materialize_tree(&BlobSource::Cas(&objs), &tree, &dst).unwrap();
        assert_eq!(fs::read(dst_p.join("a.txt")).unwrap(), payload);
        assert_eq!(
            fs::read_link(dst_p.join("link_a")).unwrap(),
            Path::new("a.txt")
        );
        assert_prefix_intact(&dst_p, ".lenrek.tmp", s3, 64);
        assert_prefix_intact(&dst_p, ".lenrek.sym", s3, 128);

        // 4. materialize_tree unlinks temp symlink when renameat_with fails (e.g. target is non-empty dir).
        let fail_dst_p = tmp.path().join("fail_dst");
        fs::create_dir_all(fail_dst_p.join("blocked/inner")).unwrap();
        let fail_dst = SafeDir::open_root(&fail_dst_p).unwrap();
        let mut sym_tree = Tree::new();
        sym_tree.insert(
            "blocked".into(),
            Entry::Symlink {
                target: "anywhere".into(),
            },
        );
        assert!(materialize_tree(&BlobSource::Cas(&objs), &sym_tree, &fail_dst).is_err());
        let leftovers: Vec<String> = fs::read_dir(&fail_dst_p)
            .unwrap()
            .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
            .collect();
        assert_eq!(
            leftovers,
            vec!["blocked"],
            "symlink rename failure must unlink .lenrek.sym.*"
        );

        // 5. reap_atomic_tmp_files_in removes ONLY strict `.lenrek.tmp.<digits>.<digits>` regular files.
        let reap_p = tmp.path().join("reap");
        fs::create_dir(&reap_p).unwrap();
        let r_pid1 = reap_p.join(".lenrek.tmp.1.1");
        let r_self = reap_p.join(format!(".lenrek.tmp.{pid}.777"));
        let k_foo = reap_p.join(".lenrek.tmp.foo");
        let k_three = reap_p.join(".lenrek.tmp.1.2.3");
        let k_dir = reap_p.join(".lenrek.tmp.1.2");
        let k_sym = reap_p.join(".lenrek.tmp.1.3");
        let k_nonutf8 = reap_p.join(OsStr::from_bytes(b".lenrek.tmp.1.\xff"));
        let k_head = reap_p.join("HEAD");
        fs::write(&r_pid1, "stale1").unwrap();
        fs::write(&r_self, "stale2").unwrap();
        fs::write(&k_foo, "keep-foo").unwrap();
        fs::write(&k_three, "keep-three").unwrap();
        fs::create_dir(&k_dir).unwrap();
        fs::write(k_dir.join("sentinel"), "keep-dir").unwrap();
        symlink(&canary, &k_sym).unwrap();
        fs::write(&k_nonutf8, "keep-raw").unwrap();
        fs::write(&k_head, "keep-head").unwrap();

        let reap_dir = SafeDir::open_root(&reap_p).unwrap();
        reap_atomic_tmp_files_in(&reap_dir);

        assert!(!r_pid1.exists());
        assert!(!r_self.exists());
        assert_eq!(fs::read_to_string(&k_foo).unwrap(), "keep-foo");
        assert_eq!(fs::read_to_string(&k_three).unwrap(), "keep-three");
        assert!(k_dir.is_dir());
        assert_eq!(
            fs::read_to_string(k_dir.join("sentinel")).unwrap(),
            "keep-dir"
        );
        assert!(
            fs::symlink_metadata(&k_sym)
                .unwrap()
                .file_type()
                .is_symlink()
        );
        assert_eq!(fs::read_to_string(&k_nonutf8).unwrap(), "keep-raw");
        assert_eq!(fs::read_to_string(&k_head).unwrap(), "keep-head");
        assert_eq!(fs::read_to_string(&canary).unwrap(), "untouched\n");
    }

    #[test]
    fn p3_m14_lock_exclusive_rejects_fifo_symlink_dir_and_tightens_mode() {
        let tmp = TempDir::new().unwrap();
        let store_p = tmp.path().join("store");
        fs::create_dir(&store_p).unwrap();
        let store = SafeDir::open_root(&store_p).unwrap();
        let lock_p = store_p.join("LOCK");

        // 1. FIFO LOCK must NOT hang and must return Tampered (both exclusive and shared).
        rustix::fs::mknodat(
            &store.fd,
            "LOCK",
            FileType::Fifo,
            Mode::from_bits_truncate(0o600),
            0,
        )
        .unwrap();
        assert!(matches!(
            lock_exclusive(&store, "LOCK"),
            Err(LenrekError::Tampered(ref m)) if m.contains("non-regular lock file")
        ));
        assert!(matches!(
            lock_shared_existing(&store, "LOCK"),
            Err(LenrekError::Tampered(ref m)) if m.contains("non-regular lock file")
        ));
        fs::remove_file(&lock_p).unwrap();

        // 2. Symlink LOCK (live and dangling) returns Tampered.
        fs::write(store_p.join("HEAD"), "dummy\n").unwrap();
        symlink("HEAD", &lock_p).unwrap();
        assert!(matches!(
            lock_exclusive(&store, "LOCK"),
            Err(LenrekError::Tampered(ref m)) if m.contains("symlinked lock file")
        ));
        fs::remove_file(&lock_p).unwrap();
        symlink("/nonexistent/lock_target", &lock_p).unwrap();
        assert!(matches!(
            lock_exclusive(&store, "LOCK"),
            Err(LenrekError::Tampered(ref m)) if m.contains("symlinked lock file")
        ));
        fs::remove_file(&lock_p).unwrap();

        // 3. Directory LOCK returns Tampered.
        fs::create_dir(&lock_p).unwrap();
        assert!(matches!(
            lock_exclusive(&store, "LOCK"),
            Err(LenrekError::Tampered(ref m)) if m.contains("non-regular lock file")
        ));
        fs::remove_dir(&lock_p).unwrap();

        // 4. 0644 regular file LOCK succeeds and is tightened to 0600.
        fs::write(&lock_p, b"").unwrap();
        fs::set_permissions(&lock_p, fs::Permissions::from_mode(0o644)).unwrap();
        assert_eq!(
            fs::symlink_metadata(&lock_p).unwrap().permissions().mode() & 0o777,
            0o644
        );
        let fd = lock_exclusive(&store, "LOCK").unwrap();
        assert_eq!(
            fs::symlink_metadata(&lock_p).unwrap().permissions().mode() & 0o777,
            0o600,
            "lock_exclusive must tighten LOCK permissions to 0600"
        );
        drop(fd);
    }

    #[test]
    fn l5_fsync_labeled_covers_store_blob_write_atomic_and_stage_file() {
        let tmp = TempDir::new().unwrap();
        let ws_p = tmp.path().join("ws");
        let objs_p = tmp.path().join("objs");
        let stage_p = tmp.path().join("stage");
        let src_p = tmp.path().join("src");
        for d in [&ws_p, &objs_p, &stage_p, &src_p] {
            fs::create_dir_all(d).unwrap();
        }
        let payload = b"durable-blob-bytes\n";
        let sha = crate::kernel::hash_blob(payload);
        fs::write(src_p.join("f.txt"), payload).unwrap();

        let ws = SafeDir::open_root(&ws_p).unwrap();
        let objs = SafeDir::open_root(&objs_p).unwrap();
        let stage = SafeDir::open_root(&stage_p).unwrap();
        let src = SafeDir::open_root(&src_p).unwrap();

        // 1. store_blob:file fault blocks publish and unlinks temp file.
        let guard = fsync_fault::arm("store_blob:file", 1);
        let err = store_blob_streaming(&objs, &src, "f.txt", &sha).unwrap_err();
        drop(guard);
        assert!(matches!(err, LenrekError::Io(ref m) if m.contains("store_blob:file")));
        assert!(!objs_p.join(&sha).exists());
        assert_eq!(fs::read_dir(&objs_p).unwrap().count(), 0);

        // Clean publish logs store_blob:file strictly before store_blob dir fsync.
        let guard_ok = fsync_fault::arm("__none__", 0);
        store_blob_streaming(&objs, &src, "f.txt", &sha).unwrap();
        let log_new = fsync_fault::take_log();
        drop(guard_ok);
        assert_eq!(log_new, vec!["store_blob:file", "store_blob"]);

        // 2. store_blob:existing_file fault blocks re-store on already-existing blob.
        let guard = fsync_fault::arm("store_blob:existing_file", 1);
        let err = store_blob_streaming(&objs, &src, "f.txt", &sha).unwrap_err();
        drop(guard);
        assert!(matches!(err, LenrekError::Io(ref m) if m.contains("store_blob:existing_file")));

        let guard_ok = fsync_fault::arm("__none__", 0);
        store_blob_streaming(&objs, &src, "f.txt", &sha).unwrap();
        let log_exist = fsync_fault::take_log();
        drop(guard_ok);
        assert_eq!(log_exist, vec!["store_blob:existing_file", "store_blob"]);

        // 3. write_atomic:file fault prevents target rename and cleans up temp file.
        let guard = fsync_fault::arm("write_atomic:file", 1);
        let err = write_atomic_fsync(&ws.fd, "meta.txt", b"v1\n", 0o644).unwrap_err();
        drop(guard);
        assert!(matches!(err, LenrekError::Io(ref m) if m.contains("write_atomic:file")));
        assert!(!ws_p.join("meta.txt").exists());
        assert_eq!(fs::read_dir(&ws_p).unwrap().count(), 0);

        let guard_ok = fsync_fault::arm("__none__", 0);
        write_atomic_fsync(&ws.fd, "meta.txt", b"v1\n", 0o644).unwrap();
        let log_atom = fsync_fault::take_log();
        drop(guard_ok);
        assert_eq!(log_atom, vec!["write_atomic:file", "write_atomic:meta.txt"]);

        // 4. apply_delta:stage_file fault prevents rename into live ws and unlinks stage file.
        let delta = [DeltaEntry {
            path: "out.txt".into(),
            old: None,
            new: Some(Entry::File {
                sha256: sha.clone(),
                exec: false,
            }),
        }];
        let guard = fsync_fault::arm("apply_delta:stage_file", 1);
        let err = apply_delta_disk(
            &ws,
            &objs,
            &stage,
            &delta,
            None,
            None,
            UnignoredPutMode::RequireExistingMatch,
        )
        .unwrap_err();
        drop(guard);
        assert!(matches!(err, LenrekError::Io(ref m) if m.contains("apply_delta:stage_file")));
        assert!(!ws_p.join("out.txt").exists());
        assert_eq!(fs::read_dir(&stage_p).unwrap().count(), 0);

        let guard_ok = fsync_fault::arm("__none__", 0);
        apply_delta_disk(
            &ws,
            &objs,
            &stage,
            &delta,
            None,
            None,
            UnignoredPutMode::RequireExistingMatch,
        )
        .unwrap();
        let log_stage = fsync_fault::take_log();
        drop(guard_ok);
        assert_eq!(
            log_stage,
            vec!["apply_delta:stage_file", "apply_delta:rename"]
        );
        assert_eq!(fs::read(ws_p.join("out.txt")).unwrap(), payload);
    }

    #[test]
    fn l7_match_live_entry_maps_toctou_errnos_to_none() {
        let tmp = TempDir::new().unwrap();
        let ws_p = tmp.path().join("ws");
        fs::create_dir(&ws_p).unwrap();
        let ws = SafeDir::open_root(&ws_p).unwrap();

        let data = b"hello\n";
        let expected_file = Entry::File {
            sha256: crate::kernel::hash_blob(data),
            exec: false,
        };
        let expected_sym = Entry::Symlink {
            target: "target.txt".into(),
        };

        // Capture valid regular-file Stat before mutating leaf to simulate TOCTOU races.
        let file_p = ws_p.join("race_file");
        fs::write(&file_p, data).unwrap();
        let st_reg = statat(&ws.fd, "race_file", AtFlags::SYMLINK_NOFOLLOW).unwrap();

        // Sanity: matching file returns Ok(Some(Some(fd))).
        assert!(
            match_live_entry(ws.root_dev, &ws.fd, "race_file", st_reg, &expected_file)
                .unwrap()
                .is_some()
        );

        // 1. openat ENOENT (file deleted after statat) -> Ok(None).
        fs::remove_file(&file_p).unwrap();
        assert!(
            match_live_entry(ws.root_dev, &ws.fd, "race_file", st_reg, &expected_file)
                .unwrap()
                .is_none()
        );

        // 2. openat ELOOP (file replaced by symlink after statat) -> Ok(None).
        symlink("target.txt", &file_p).unwrap();
        assert!(
            match_live_entry(ws.root_dev, &ws.fd, "race_file", st_reg, &expected_file)
                .unwrap()
                .is_none()
        );
        fs::remove_file(&file_p).unwrap();

        // 3. Directory replacement after statat (ISDIR / non-regular) -> Ok(None).
        fs::create_dir(&file_p).unwrap();
        assert!(
            match_live_entry(ws.root_dev, &ws.fd, "race_file", st_reg, &expected_file)
                .unwrap()
                .is_none()
        );
        fs::remove_dir(&file_p).unwrap();

        // 4. FIFO replacement after statat (non-blocking, non-regular) -> Ok(None).
        rustix::fs::mknodat(
            &ws.fd,
            "race_file",
            FileType::Fifo,
            Mode::from_bits_truncate(0o600),
            0,
        )
        .unwrap();
        assert!(
            match_live_entry(ws.root_dev, &ws.fd, "race_file", st_reg, &expected_file)
                .unwrap()
                .is_none()
        );
        fs::remove_file(&file_p).unwrap();

        // 5. EACCES (0000 regular file) is NOT a TOCTOU mismatch -> still propagates Err(Io).
        fs::write(&file_p, data).unwrap();
        fs::set_permissions(&file_p, fs::Permissions::from_mode(0o000)).unwrap();
        assert!(matches!(
            match_live_entry(ws.root_dev, &ws.fd, "race_file", st_reg, &expected_file),
            Err(LenrekError::Io(_))
        ));
        fs::set_permissions(&file_p, fs::Permissions::from_mode(0o644)).unwrap();

        // Capture valid symlink Stat before mutating leaf to simulate readlinkat TOCTOU races.
        let sym_p = ws_p.join("race_sym");
        symlink("target.txt", &sym_p).unwrap();
        let st_sym = statat(&ws.fd, "race_sym", AtFlags::SYMLINK_NOFOLLOW).unwrap();

        // Sanity: matching symlink returns Ok(Some(None)).
        assert!(
            match_live_entry(ws.root_dev, &ws.fd, "race_sym", st_sym, &expected_sym)
                .unwrap()
                .is_some()
        );

        // 6. readlinkat ENOENT (symlink deleted after statat) -> Ok(None).
        fs::remove_file(&sym_p).unwrap();
        assert!(
            match_live_entry(ws.root_dev, &ws.fd, "race_sym", st_sym, &expected_sym)
                .unwrap()
                .is_none()
        );

        // 7. readlinkat EINVAL (symlink replaced by regular file after statat) -> Ok(None).
        fs::write(&sym_p, data).unwrap();
        assert!(
            match_live_entry(ws.root_dev, &ws.fd, "race_sym", st_sym, &expected_sym)
                .unwrap()
                .is_none()
        );
    }
}
