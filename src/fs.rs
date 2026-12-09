use crate::kernel::{
    BlobHasher, CONFIG_FILE, DeltaEntry, Entry, LawConfig, LenrekError, Result, STORE_DIR, Tree,
    is_ignored, matches_prefix, normalize_rel_path,
};
use rustix::fd::{AsFd, AsRawFd, OwnedFd};
use rustix::fs::{
    AtFlags, FileType, FlockOperation, Mode, OFlags, RawDir, RenameFlags, ResolveFlags, Stat,
    copy_file_range, fchmod, flock, fstat, fsync, ioctl_ficlone, mkdirat, open, openat, openat2,
    readlinkat, renameat_with, statat, symlinkat, unlinkat,
};
use rustix::io::Errno;
use rustix::process::getuid;
use std::collections::{BTreeSet, HashSet};
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

static TMP_SEQ: AtomicU64 = AtomicU64::new(1);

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

    pub fn open_subdir(&self, rel: &str) -> Result<Self> {
        let norm = normalize_rel_path(rel)?;
        let fd = openat2(
            &self.fd,
            &norm,
            OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC,
            Mode::empty(),
            ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS,
        )
        .map_err(io_err)?;
        let st = fstat(&fd).map_err(io_err)?;
        if st.st_dev != self.root_dev {
            return Err(LenrekError::Invalid(format!(
                "cross-device directory `{norm}`"
            )));
        }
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
                let pfd = openat2(
                    &self.fd,
                    parent,
                    OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC,
                    Mode::empty(),
                    ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS,
                )
                .map_err(io_err)?;
                if fstat(&pfd).map_err(io_err)?.st_dev != self.root_dev {
                    return Err(LenrekError::Invalid("cross-device parent".into()));
                }
                Ok((pfd, leaf.to_string()))
            }
        }
    }

    fn open_subdir_opt(&self, rel: &str) -> Result<Option<OwnedFd>> {
        let norm = normalize_rel_path(rel)?;
        let fd = match openat2(
            &self.fd,
            &norm,
            OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC,
            Mode::empty(),
            ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS,
        ) {
            Ok(fd) => fd,
            Err(Errno::NOENT | Errno::NOTDIR | Errno::LOOP) => return Ok(None),
            Err(e) => return Err(io_err(e)),
        };
        if fstat(&fd).map_err(io_err)?.st_dev != self.root_dev {
            return Err(LenrekError::Invalid(format!(
                "cross-device directory `{norm}`"
            )));
        }
        Ok(Some(fd))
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
        let fd = openat2(
            &self.fd,
            &norm,
            OFlags::RDONLY | OFlags::NONBLOCK | OFlags::CLOEXEC,
            Mode::empty(),
            ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS,
        )
        .map_err(io_err)?;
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
        read_all_fd(&fd, st.st_size as usize)
    }

    pub fn read_file_capped(&self, rel: &str, max_bytes: usize) -> Result<(Option<Vec<u8>>, u64)> {
        let (fd, st) = self.open_file_ro(rel)?;
        if st.st_size < 0 || (st.st_size as u64) > max_bytes as u64 {
            return Ok((None, st.st_size.max(0) as u64));
        }
        let mut out = Vec::with_capacity((st.st_size as usize).min(max_bytes));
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

    pub fn read_file_bytes_opt(&self, rel: &str) -> Result<Option<Vec<u8>>> {
        let norm = normalize_rel_path(rel)?;
        match openat2(
            &self.fd,
            &norm,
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
                Ok(Some(read_all_fd(&fd, st.st_size as usize)?))
            }
        }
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
                let fd = openat2(
                    &self.fd,
                    &prefix,
                    OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC,
                    Mode::empty(),
                    ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS,
                )
                .map_err(io_err)?;
                if fstat(&fd).map_err(io_err)?.st_dev != self.root_dev {
                    return Err(LenrekError::Invalid(format!(
                        "mount point `{prefix}` disallowed"
                    )));
                }
                fd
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
            fsync(&bfd).map_err(io_err)?;
            fsync_dir_fd(&objs.fd, "store_blob")?;
            return Ok(());
        }
        return Err(LenrekError::Tampered(format!(
            "non-regular object `{}`",
            &expected_sha[..12]
        )));
    }
    let (sfd, _) = src.open_file_ro(rel)?;
    let tmp = format!(
        ".lenrek.tmp.{}.{}",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    );
    let dfd = openat(
        &objs.fd,
        &tmp,
        OFlags::WRONLY | OFlags::CREATE | OFlags::EXCL | OFlags::NOFOLLOW | OFlags::CLOEXEC,
        Mode::from_bits_truncate(0o444),
    )
    .map_err(io_err)?;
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
        fsync(&dfd).map_err(io_err)?;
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

pub fn read_dir_names(dir_fd: &impl AsFd) -> Result<Vec<String>> {
    let mut names = Vec::new();
    let mut buf = [const { std::mem::MaybeUninit::<u8>::uninit() }; 8192];
    let mut rd = RawDir::new(dir_fd, &mut buf);
    while let Some(res) = rd.next() {
        let entry = res.map_err(io_err)?;
        let s = entry
            .file_name()
            .to_str()
            .map_err(|_| LenrekError::Invalid("non-UTF-8 filename".into()))?;
        if s != "." && s != ".." {
            names.push(s.to_string());
        }
    }
    Ok(names)
}

pub fn read_all_fd(fd: &impl AsFd, hint: usize) -> Result<Vec<u8>> {
    let mut out = Vec::with_capacity(hint);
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

pub fn copy_fd(src: &impl AsFd, dst: &impl AsFd) -> Result<()> {
    if ioctl_ficlone(dst, src).is_ok() {
        return Ok(());
    }
    loop {
        match copy_file_range(src, None, dst, None, 1 << 20) {
            Ok(0) => return Ok(()),
            Ok(_) => continue,
            Err(Errno::INTR) => continue,
            Err(Errno::XDEV | Errno::NOSYS | Errno::INVAL) => break,
            Err(e) => return Err(io_err(e)),
        }
    }
    let mut buf = [0u8; 32768];
    loop {
        let n = match rustix::io::read(src, &mut buf) {
            Ok(0) => return Ok(()),
            Ok(n) => n,
            Err(Errno::INTR | Errno::AGAIN) => continue,
            Err(e) => return Err(io_err(e)),
        };
        write_all_fd(dst, &buf[..n])?;
    }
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

pub fn write_atomic_fsync(dir_fd: &impl AsFd, leaf: &str, bytes: &[u8], mode: u32) -> Result<()> {
    let tmp = format!(
        ".lenrek.tmp.{}.{}",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    );
    let fd = openat(
        dir_fd,
        &tmp,
        OFlags::WRONLY | OFlags::CREATE | OFlags::EXCL | OFlags::NOFOLLOW | OFlags::CLOEXEC,
        Mode::from_bits_truncate(mode),
    )
    .map_err(io_err)?;
    let res = (|| {
        write_all_fd(&fd, bytes)?;
        let _ = fchmod(&fd, Mode::from_bits_truncate(mode));
        fsync(&fd).map_err(io_err)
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

pub fn lock_exclusive(dir_fd: &impl AsFd, leaf: &str) -> Result<OwnedFd> {
    let fd = openat(
        dir_fd,
        leaf,
        OFlags::RDWR | OFlags::CREATE | OFlags::NOFOLLOW | OFlags::CLOEXEC,
        Mode::from_bits_truncate(0o600),
    )
    .map_err(io_err)?;
    flock(&fd, FlockOperation::LockExclusive).map_err(io_err)?;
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
            flock(&fd, FlockOperation::LockShared).map_err(io_err)?;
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
                let tmp = format!(
                    ".lenrek.tmp.{}.{}",
                    std::process::id(),
                    TMP_SEQ.fetch_add(1, Ordering::Relaxed)
                );
                let dfd = openat(
                    &pfd,
                    &tmp,
                    OFlags::WRONLY
                        | OFlags::CREATE
                        | OFlags::EXCL
                        | OFlags::NOFOLLOW
                        | OFlags::CLOEXEC,
                    Mode::from_bits_truncate(mode),
                )
                .map_err(io_err)?;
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
                let tmp = format!(
                    ".lenrek.sym.{}.{}",
                    std::process::id(),
                    TMP_SEQ.fetch_add(1, Ordering::Relaxed)
                );
                symlinkat(target, &pfd, &tmp).map_err(io_err)?;
                renameat_with(&pfd, &tmp, &pfd, &leaf, RenameFlags::empty()).map_err(io_err)?;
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
            let fd = openat(
                pfd,
                leaf,
                OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
                Mode::empty(),
            )
            .map_err(io_err)?;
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
            let raw = readlinkat(pfd, leaf, Vec::new()).map_err(io_err)?;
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
fn sync_preserved_live_entry(ws: &SafeDir, rel: &str, expected: &Entry) -> Result<bool> {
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
                && let Ok((pfd, leaf)) = ws.open_parent(anc)
                && let Ok(st) = statat(&pfd, &leaf, AtFlags::SYMLINK_NOFOLLOW)
                && FileType::from_raw_mode(st.st_mode as _) != FileType::Directory
            {
                return Err(LenrekError::Invalid(format!(
                    "ancestor `{anc}` is not a directory"
                )));
            }
        }
        if let Ok((pfd, leaf)) = ws.open_parent(&d.path)
            && let Ok(st) = statat(&pfd, &leaf, AtFlags::SYMLINK_NOFOLLOW)
        {
            if FileType::from_raw_mode(st.st_mode as _) == FileType::Directory {
                check_dir_empty_after(ws, &d.path, &deletes)?;
            } else if d.old.is_none()
                && !entry_matches_disk(ws.root_dev, &pfd, &leaf, st, d.new.as_ref().unwrap())?
            {
                return Err(LenrekError::Invalid(format!(
                    "untracked entry exists at `{}`",
                    d.path
                )));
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
        if let Ok((pfd, leaf)) = ws.open_parent(&d.path) {
            ensure_dir_writable(&pfd);
            match unlinkat(&pfd, &leaf, AtFlags::empty()) {
                Ok(()) | Err(Errno::NOENT) => fsync_dir_fd(&pfd, "apply_delta:unlink")?,
                Err(Errno::ISDIR) => {}
                Err(e) => return Err(io_err(e)),
            }
            let mut cur = d.path.as_str();
            while let Some((par, _)) = cur.rsplit_once('/') {
                parents_to_prune.insert(par.to_string());
                cur = par;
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
        if let Ok((pfd, leaf)) = ws.open_parent(&dir) {
            ensure_dir_writable(&pfd);
            match unlinkat(&pfd, &leaf, AtFlags::REMOVEDIR) {
                Ok(()) | Err(Errno::NOENT) => fsync_dir_fd(&pfd, "apply_delta:rmdir")?,
                Err(_) => {}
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
                    copy_fd(&sfd, &dfd)?;
                    fchmod(&dfd, Mode::from_bits_truncate(mode)).map_err(io_err)?;
                    fsync(&dfd).map_err(io_err)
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
    leaf: &str,
    expected_dev: Option<u64>,
) -> Result<(OwnedFd, Stat)> {
    let opath = openat2(
        parent_fd,
        leaf,
        OFlags::PATH | OFlags::DIRECTORY | OFlags::CLOEXEC,
        Mode::empty(),
        ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS | ResolveFlags::NO_XDEV,
    )
    .map_err(|e| match e {
        Errno::XDEV => LenrekError::Invalid(format!("mount boundary refused at `{leaf}`")),
        Errno::LOOP => LenrekError::Invalid(format!("symlink refused at `{leaf}`")),
        other => io_err(other),
    })?;
    let st = fstat(&opath).map_err(io_err)?;
    if FileType::from_raw_mode(st.st_mode as _) != FileType::Directory {
        return Err(LenrekError::Invalid(format!("not a directory `{leaf}`")));
    }
    if let Some(dev) = expected_dev
        && st.st_dev != dev
    {
        return Err(LenrekError::Invalid(format!(
            "cross-device directory `{leaf}`"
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

    let mut stack = vec![String::new()];
    let mut dirs_to_rmdir = Vec::new();
    let mut first_err: Option<LenrekError> = None;
    let mut record_err = |e: LenrekError| {
        if first_err.is_none() {
            first_err = Some(e);
        }
    };

    while let Some(rel) = stack.pop() {
        let dir_owned = if rel.is_empty() {
            None
        } else {
            match openat2(
                &root_fd,
                &rel,
                OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC,
                Mode::empty(),
                ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS | ResolveFlags::NO_XDEV,
            ) {
                Ok(fd) => match fstat(&fd) {
                    Ok(st) if st.st_dev == root_dev => {
                        ensure_dir_writable(&fd);
                        Some(fd)
                    }
                    Ok(_) => {
                        record_err(LenrekError::Invalid(format!(
                            "cross-device directory `{rel}`"
                        )));
                        continue;
                    }
                    Err(e) => {
                        record_err(io_err(e));
                        continue;
                    }
                },
                Err(Errno::NOENT) => continue,
                Err(Errno::XDEV) => {
                    record_err(LenrekError::Invalid(format!(
                        "mount boundary refused at `{rel}`"
                    )));
                    continue;
                }
                Err(e) => {
                    record_err(io_err(e));
                    continue;
                }
            }
        };
        let dir_fd = dir_owned.as_ref().unwrap_or(&root_fd);
        let names = match read_dir_names(dir_fd) {
            Ok(n) => n,
            Err(e) => {
                record_err(e);
                continue;
            }
        };
        for name in names {
            let st = match statat(dir_fd, &name, AtFlags::SYMLINK_NOFOLLOW) {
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
                    match open_child_dir_opath_noxdev(dir_fd, &name, Some(root_dev)) {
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
                let child_rel = if rel.is_empty() {
                    name
                } else {
                    format!("{rel}/{name}")
                };
                dirs_to_rmdir.push(child_rel.clone());
                stack.push(child_rel);
            } else {
                // Regular files, symlinks (never followed), FIFOs, sockets: unlink directly.
                match unlinkat(dir_fd, &name, AtFlags::empty()) {
                    Ok(()) | Err(Errno::NOENT) => {}
                    Err(e) => record_err(io_err(e)),
                }
            }
        }
    }

    for sub_rel in dirs_to_rmdir.into_iter().rev() {
        match sub_rel.rsplit_once('/') {
            None => match unlinkat(&root_fd, &sub_rel, AtFlags::REMOVEDIR) {
                Ok(()) | Err(Errno::NOENT) => {}
                Err(e) => record_err(io_err(e)),
            },
            Some((par, leaf)) => match openat2(
                &root_fd,
                par,
                OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC,
                Mode::empty(),
                ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS | ResolveFlags::NO_XDEV,
            ) {
                Ok(pfd) => match fstat(&pfd) {
                    Ok(st) if st.st_dev == root_dev => {
                        match unlinkat(&pfd, leaf, AtFlags::REMOVEDIR) {
                            Ok(()) | Err(Errno::NOENT) => {}
                            Err(e) => record_err(io_err(e)),
                        }
                    }
                    Ok(_) => record_err(LenrekError::Invalid(format!(
                        "cross-device directory `{par}`"
                    ))),
                    Err(e) => record_err(io_err(e)),
                },
                Err(Errno::NOENT) => {}
                Err(Errno::XDEV) => record_err(LenrekError::Invalid(format!(
                    "mount boundary refused at `{par}`"
                ))),
                Err(e) => record_err(io_err(e)),
            },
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

fn parse_lease_target(lease_name: &str) -> Option<&str> {
    let target = lease_name.strip_prefix('.')?.strip_suffix(".lock")?;
    if !(target.starts_with("work-") || target.starts_with("tmp-")) {
        return None;
    }
    ensure_single_segment(target).ok()?;
    Some(target)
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
        if rest.starts_with("active") || "active ".starts_with(rest) {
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
            if ensure_single_segment(name).is_err() {
                return LeaseState::Ambiguous;
            }
            match (dev_s.parse::<u64>(), ino_s.parse::<u64>()) {
                (Ok(dev), Ok(ino)) => LeaseState::Active { name, dev, ino },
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
    let Ok(names) = read_dir_names(&scan_fd) else {
        return;
    };
    drop(scan_fd);
    for lease_name in names {
        let Some(target_name) = parse_lease_target(&lease_name) else {
            continue;
        };
        let Ok(lfd) = openat2(
            parent_fd,
            &lease_name,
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
        let Ok(cur_st) = statat(parent_fd, &lease_name, AtFlags::SYMLINK_NOFOLLOW) else {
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
                    let _ = unlinkat(parent_fd, &lease_name, AtFlags::empty());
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
                        let _ = unlinkat(parent_fd, &lease_name, AtFlags::empty());
                    }
                    Ok(dir_fd) => {
                        let ok_empty = fstat(&dir_fd).ok().is_some_and(|st| {
                            FileType::from_raw_mode(st.st_mode as _) == FileType::Directory
                                && st.st_dev == parent_dev
                                && st.st_uid == uid
                                && (st.st_mode & 0o777) == 0o700
                        }) && read_dir_names(&dir_fd)
                            .ok()
                            .is_some_and(|entries| entries.is_empty());
                        drop(dir_fd);
                        if ok_empty
                            && matches!(
                                unlinkat(parent_fd, target_name, AtFlags::REMOVEDIR),
                                Ok(()) | Err(Errno::NOENT)
                            )
                        {
                            let _ = unlinkat(parent_fd, &lease_name, AtFlags::empty());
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
                    let _ = unlinkat(parent_fd, &lease_name, AtFlags::empty());
                }
            }
            LeaseState::Ambiguous => {}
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
}
