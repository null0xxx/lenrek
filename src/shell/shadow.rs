use crate::kernel::{
    EntryState, LenrekError, Manifest, Result, is_internal_component, load_verified_blob,
    normalize_rel_path, path_matches_prefix,
};
use std::fs::{self, File};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static COUNTER: AtomicU64 = AtomicU64::new(1);

pub struct ShadowGuard {
    pub path: PathBuf,
}
impl Drop for ShadowGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn current_uid() -> u32 {
    #[cfg(unix)]
    {
        rustix::process::getuid().as_raw()
    }
    #[cfg(not(unix))]
    {
        0
    }
}

pub fn ensure_private_dir_0700(dir: &Path) -> Result<()> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::{DirBuilderExt, MetadataExt, PermissionsExt};
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(dir)?;
        let m = fs::symlink_metadata(dir)?;
        if m.file_type().is_symlink()
            || !m.is_dir()
            || m.uid() != current_uid()
            || (m.permissions().mode() & 0o077) != 0
        {
            return Err(LenrekError::Invalid(format!(
                "unsafe shadow dir {}",
                dir.display()
            )));
        }
    }
    #[cfg(not(unix))]
    fs::create_dir_all(dir)?;
    Ok(())
}

fn shadow_base_dir() -> Result<PathBuf> {
    let base = if let Some(xdg) = std::env::var_os("XDG_CACHE_HOME").filter(|v| !v.is_empty()) {
        PathBuf::from(xdg).join("lenrek")
    } else if let Some(home) = std::env::var_os("HOME").filter(|v| !v.is_empty()) {
        PathBuf::from(home).join(".cache").join("lenrek")
    } else {
        std::env::temp_dir().join(format!("lenrek-{}", current_uid()))
    };
    ensure_private_dir_0700(&base)?;
    fs::canonicalize(&base).map_err(Into::into)
}

pub fn new_shadow_dir(ws: &Path, label: &str) -> Result<ShadowGuard> {
    let dir = shadow_base_dir()?.join(format!(
        "{label}-{}-{}",
        std::process::id(),
        COUNTER.fetch_add(1, Ordering::Relaxed)
    ));
    ensure_private_dir_0700(&dir)?;
    let (canon_ws, canon_dst) = (fs::canonicalize(ws)?, fs::canonicalize(&dir)?);
    if canon_dst.starts_with(&canon_ws) || canon_ws.starts_with(&canon_dst) {
        return Err(LenrekError::Invalid("shadow dir overlaps workspace".into()));
    }
    Ok(ShadowGuard { path: canon_dst })
}

pub fn check_exclude_safe(tracked: &Manifest, exclude: &[String]) -> Result<()> {
    for ex in exclude {
        if let Some(p) = tracked.keys().find(|p| path_matches_prefix(p, ex)) {
            return Err(LenrekError::Invalid(format!(
                "refusing [law].exclude `{ex}` covering tracked `{p}`"
            )));
        }
    }
    Ok(())
}

pub fn clone_shadow(
    ws: &Path,
    tracked: &Manifest,
    exclude: &[String],
    label: &str,
) -> Result<ShadowGuard> {
    check_exclude_safe(tracked, exclude)?;
    let guard = new_shadow_dir(ws, label)?;
    clone_dir_recursive(&fs::canonicalize(ws)?, &guard.path, "", exclude)?;
    Ok(guard)
}

fn clone_dir_recursive(
    src_dir: &Path,
    dst_dir: &Path,
    rel_prefix: &str,
    exclude: &[String],
) -> Result<()> {
    for entry in fs::read_dir(src_dir)? {
        let entry = entry?;
        let fname = entry.file_name();
        let name = fname
            .to_str()
            .ok_or_else(|| LenrekError::Invalid("non-UTF-8 workspace entry".into()))?;
        if is_internal_component(name) {
            continue;
        }
        let rel = if rel_prefix.is_empty() {
            name.to_string()
        } else {
            format!("{rel_prefix}/{name}")
        };
        if exclude.iter().any(|ex| path_matches_prefix(&rel, ex)) {
            continue;
        }
        let (src_p, dst_p) = (src_dir.join(&fname), dst_dir.join(&fname));
        let meta = fs::symlink_metadata(&src_p)?;
        let ft = meta.file_type();
        if ft.is_symlink() {
            let target = fs::read_link(&src_p)?;
            #[cfg(unix)]
            std::os::unix::fs::symlink(&target, &dst_p)?;
            #[cfg(not(unix))]
            return Err(LenrekError::Invalid(format!(
                "symlinks unsupported: {}",
                target.display()
            )));
        } else if ft.is_dir() {
            ensure_private_dir_0700(&dst_p)?;
            clone_dir_recursive(&src_p, &dst_p, &rel, exclude)?;
        } else if ft.is_file() {
            reflink_copy::reflink_or_copy(&src_p, &dst_p)?;
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                fs::set_permissions(
                    &dst_p,
                    fs::Permissions::from_mode(meta.permissions().mode() & 0o777),
                )?;
            }
        }
    }
    Ok(())
}

pub fn materialize_from_store(ws: &Path, manifest: &Manifest, label: &str) -> Result<ShadowGuard> {
    let guard = new_shadow_dir(ws, label)?;
    for (rel, state) in manifest {
        let dst = guard.path.join(normalize_rel_path(rel)?);
        if let Some(p) = dst.parent() {
            fs::create_dir_all(p)?;
        }
        match state {
            EntryState::File { mode, sha256 } => {
                let mut f = File::create(&dst)?;
                f.write_all(&load_verified_blob(ws, sha256)?)?;
                f.sync_all()?;
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    fs::set_permissions(&dst, fs::Permissions::from_mode(mode & 0o777))?;
                }
                #[cfg(not(unix))]
                let _ = mode;
            }
            EntryState::Symlink { target } => {
                #[cfg(unix)]
                std::os::unix::fs::symlink(target, &dst)?;
                #[cfg(not(unix))]
                return Err(LenrekError::Invalid(format!(
                    "symlinks unsupported: {target}"
                )));
            }
        }
    }
    Ok(guard)
}
