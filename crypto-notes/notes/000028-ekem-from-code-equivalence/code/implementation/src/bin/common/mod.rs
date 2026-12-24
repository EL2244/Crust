//! Code shared by the two programs: files, pipes and the allocator.
use ekem::*;
use std::fs::{self, File};
use std::io::{BufReader, ErrorKind, Write};
use std::os::{fd::AsFd, unix::fs::OpenOptionsExt};

#[global_allocator]
static MEMORY: WipingAllocator = WipingAllocator;

pub const USAGE: &str = "usage: keygen SECRETFILE [HEDGEFILE] > public | encaps KEYFILE [HEDGEFILE] < public > ct | \
decaps KEYFILE SECRETFILE < ct";

/// Runs keygen, encaps or decaps. The last two first remove an existing key file if it is empty or has the length of a shared key file.
/// No other file is replaced. The key file is created atomically, before anything is written to standard output.
pub fn run(call: &str, par: Params, files: &[String], why: impl Fn(Error) -> String) -> Result<(), String> {
    forbid_dumps().then_some(()).ok_or("cannot switch core dumps off")?;
    let (path, more) = match (call, files) {
        ("keygen" | "encaps", [path]) => (path, None),
        ("keygen" | "encaps" | "decaps", [path, more]) if path != more => (path, Some(more)),
        _ => Err(USAGE)?,
    };
    let free = match fs::symlink_metadata(path) {
        Ok(x) => call != "keygen" && x.is_file() && [0, 129].contains(&x.len()) && fs::remove_file(path).is_ok(),
        Err(e) => e.kind() == ErrorKind::NotFound,
    };
    free.then_some(()).ok_or("the key file exists or cannot be checked")?;
    let file = |x: &dyn AsFd| x.as_fd().try_clone_to_owned().map(File::from).map_err(|_| "no standard input or output");
    let (buffered, part) = (|f| BufReader::with_capacity(1 << 16, f), format!("{path}.part.{}", std::process::id()));
    let (mut inp, mut out) = (buffered(file(&std::io::stdin())?), file(&std::io::stdout())?);
    let hedge = || {
        more.map_or(Ok(vec![0; 32]), fs::read).ok().and_then(|x| Box::<[u8; 32]>::try_from(x).ok()).ok_or("cannot read a hedge of 32 bytes")
    };
    let (text, key) = match call {
        "keygen" => keygen(par, &*hedge()?).map(|k| (vec![], k)),
        "encaps" => encaps(par, &*hedge()?, &mut inp),
        _ => decaps(par, &mut buffered(File::open(&files[1]).map_err(|_| "cannot open the secret key")?), &mut inp).map(|k| (vec![], k)),
    }
    .map_err(why)?;
    let mut f = File::options().write(true).create_new(true).mode(0o600).open(&part).map_err(|_| "cannot write the key file")?;
    let wrote = if call == "keygen" { f.write_all(key.bytes()) } else { writeln!(f, "{}", hex(key.bytes())) };
    let linked = wrote.and_then(|_| f.sync_all()).and_then(|_| fs::hard_link(&part, path));
    fs::remove_file(&part).and(linked).map_err(|_| "cannot write the key file")?;
    Ok(out
        .write_all(if call == "keygen" { &key.bytes()[..par.public_len()] } else { &text })
        .map_err(|_| "the key is saved, but the output failed")?)
}
pub fn end(done: Result<(), String>) {
    if let Err(why) = done {
        eprintln!("ERROR: {why}");
        std::process::exit(1)
    }
}
