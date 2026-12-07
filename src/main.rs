#![forbid(unsafe_code)]

use lenrek::kernel::{CollapseMode, LenrekError, Result};
use lenrek::shell::{self, confirm_tty, probe};
use std::path::PathBuf;
use std::process::ExitCode;
use std::str::FromStr;

const HELP: &str = "\
lenrek — sovereign proof-carrying reality kernel (W, L, Δ, Unitary Proof)

USAGE:
  lenrek init
  lenrek status [--json]
  lenrek run [-m <msg>] [--collapse ask|auto|never] [--amend-law] -- <cmd...>
  lenrek log [--limit <N>] [--json]
  lenrek show [id] [--json]
  lenrek verify [id] [--structural] [--allow-unsafe-replay]
  lenrek revert [--amend-law] [--collapse ask|never]
";

fn next_val(args: &[String], i: &mut usize, flag: &str) -> Result<String> {
    *i += 1;
    args.get(*i)
        .cloned()
        .ok_or_else(|| LenrekError::Usage(format!("missing value for {flag}")))
}

fn dispatch(args: &[String]) -> Result<()> {
    let ws = PathBuf::from(".");
    let Some(cmd) = args.first().map(String::as_str) else {
        print!("{HELP}");
        return Ok(());
    };
    match cmd {
        "-h" | "--help" | "help" => {
            print!("{HELP}");
            Ok(())
        }
        "-V" | "--version" => {
            println!("lenrek {}", env!("CARGO_PKG_VERSION"));
            Ok(())
        }
        "init" => {
            if args.len() == 1 {
                shell::init(&ws)
            } else {
                Err(LenrekError::Usage("`init` takes no args".into()))
            }
        }
        "status" => match &args[1..] {
            [] => shell::status(&ws, false),
            [f] if f == "--json" => shell::status(&ws, true),
            _ => Err(LenrekError::Usage("unexpected args to `status`".into())),
        },
        "run" => {
            let (mut msg, mut col, mut amend, mut i, mut child) = (None, None, false, 1, vec![]);
            while i < args.len() {
                match args[i].as_str() {
                    "-m" | "--message" => msg = Some(next_val(args, &mut i, "-m")?),
                    "--collapse" => {
                        col = Some(CollapseMode::from_str(&next_val(
                            args,
                            &mut i,
                            "--collapse",
                        )?)?)
                    }
                    "--amend-law" => amend = true,
                    "--" => {
                        child = args[i + 1..].to_vec();
                        break;
                    }
                    o => return Err(LenrekError::Usage(format!("unknown flag `{o}`"))),
                }
                i += 1;
            }
            shell::run_transition(&ws, &child, msg, col, amend, confirm_tty)
        }
        "log" => {
            let (mut limit, mut json, mut i) = (20usize, false, 1);
            while i < args.len() {
                match args[i].as_str() {
                    "--json" => json = true,
                    "--limit" => {
                        limit = next_val(args, &mut i, "--limit")?
                            .parse()
                            .map_err(|_| LenrekError::Usage("bad --limit".into()))?
                    }
                    o => return Err(LenrekError::Usage(format!("unknown flag `{o}`"))),
                }
                i += 1;
            }
            shell::log_chain(&ws, limit, json)
        }
        "show" => {
            let (mut id, mut json) = (None, false);
            for a in &args[1..] {
                match a.as_str() {
                    "--json" => json = true,
                    s if !s.starts_with('-') && id.is_none() => id = Some(s.to_string()),
                    o => return Err(LenrekError::Usage(format!("unexpected `{o}`"))),
                }
            }
            shell::show_node(&ws, id.as_deref(), json)
        }
        "verify" => {
            let (mut id, mut structural, mut unsafe_r) = (None, false, false);
            for a in &args[1..] {
                match a.as_str() {
                    "--structural" => structural = true,
                    "--allow-unsafe-replay" => unsafe_r = true,
                    s if !s.starts_with('-') && id.is_none() => id = Some(s.to_string()),
                    o => return Err(LenrekError::Usage(format!("unexpected `{o}`"))),
                }
            }
            shell::verify(&ws, id.as_deref(), structural, unsafe_r)
        }
        "revert" => {
            let (mut amend, mut col, mut i) = (false, None, 1);
            while i < args.len() {
                match args[i].as_str() {
                    "--amend-law" => amend = true,
                    "--collapse" => {
                        col = Some(CollapseMode::from_str(&next_val(
                            args,
                            &mut i,
                            "--collapse",
                        )?)?)
                    }
                    o => return Err(LenrekError::Usage(format!("unknown flag `{o}`"))),
                }
                i += 1;
            }
            shell::revert(&ws, amend, col, confirm_tty)
        }
        o => Err(LenrekError::Usage(format!("unknown command `{o}`"))),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().map(String::as_str) == Some("__exec") {
        return ExitCode::from(probe::exec_child(&args[1..]) as u8);
    }
    match dispatch(&args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::from(e.exit_code() as u8)
        }
    }
}
