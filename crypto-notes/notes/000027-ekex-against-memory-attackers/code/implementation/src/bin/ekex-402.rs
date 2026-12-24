//! One party on standard input and output. The key goes to the file named by --key, and figures to standard error.
use ekex_402::*;
use std::os::fd::AsFd;
use std::os::unix::fs::OpenOptionsExt;
use std::{fs::File, io::Write, process::exit};

#[global_allocator]
static MEMORY: WipingAllocator = WipingAllocator;

fn stop(why: &str) -> ! {
    eprintln!("no key: {why}");
    exit(1)
}
fn main() {
    if !forbid_dumps() {
        stop("core dumps cannot be switched off")
    }
    let args: Vec<String> = std::env::args().collect();
    let option = |name: &str| {
        let value = |i: usize| args.get(i + 1).filter(|v| !v.starts_with("--")).unwrap_or_else(|| stop(&format!("{name} needs a value")));
        args.iter().position(|a| a == name).map(value)
    };
    let role = match args.get(1).map(|a| &a[..]) {
        Some("alice") if args.len() > 2 => Role::Alice,
        Some("bob") if args.len() > 2 => Role::Bob,
        _ => stop("usage: ekex-402 alice|bob parameter-file [--key file]"),
    };
    let text = std::fs::read_to_string(&args[2]).unwrap_or_else(|_| stop("the parameter file cannot be read"));
    let par = Params::parse(&text).unwrap_or_else(|_| stop("the parameter file is not valid"));
    let create = |path| File::options().write(true).create_new(true).mode(0o600).open(path);
    let key_file = option("--key").map(|path| create(path).unwrap_or_else(|_| stop("the key file exists or cannot be created")));
    let mut entropy: Box<dyn Entropy> = match option("--kat") {
        None => Box::new(SystemEntropy),
        #[cfg(feature = "testing")]
        Some(v) => Box::new(KnownAnswer(role, v.parse().unwrap_or_else(|_| stop("--kat needs a number")))),
        #[cfg(not(feature = "testing"))]
        Some(_) => stop("--kat needs a build with the feature 'testing'"),
    };
    let file = |x: &dyn AsFd| File::from(x.as_fd().try_clone_to_owned().unwrap());
    let (key, r) = exchange(role, &par, &mut *entropy, file(&std::io::stdin()), file(&std::io::stdout()));
    let report = format!(
        "{} ({BACKEND}): {} runs, {} kept, {} batches, {} key-hash calls, {} communication rounds, {} + {} bytes, 2^{:.2} multiply-adds, {:.1} CPU s, {:.1} MB\n",
        args[1], r.runs, r.kept, r.batches, r.calls, r.rounds, r.bytes[0], r.bytes[1], (r.products as f64).log2(), r.usage.0, r.usage.1 as f64 / 1e6
    );
    eprint!("{report}");
    let key = key.unwrap_or_else(|e| stop(&format!("{e:?}")));
    let hex = |x: &[u8]| x.iter().map(|b| format!("{b:02x}")).collect::<String>();
    if let (Some(v), Role::Bob) = (option("--kat"), role) {
        let line = format!("{} {v} {} {} {}\n", args[2], hex(&r.digests[0]), hex(&r.digests[1]), hex(key.bytes()));
        eprint!("{line}");
    }
    if let Some(mut f) = key_file {
        writeln!(f, "{}", hex(key.bytes())).unwrap_or_else(|_| stop("the key file cannot be written"));
    }
}
