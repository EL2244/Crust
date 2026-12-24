//! One party on standard input and output. The keys go to the file named by --keys, and figures to standard error.
use ekex::*;
use std::os::fd::AsFd;
use std::os::unix::fs::OpenOptionsExt;
use std::{fs::File, io::Write, process::exit, time::Duration};

#[global_allocator]
static MEMORY: WipingAllocator = WipingAllocator;

fn stop(why: &str) -> ! {
    eprintln!("ekex: no key: {why}");
    exit(1)
}
fn main() {
    if !forbid_dumps() {
        stop("core dumps cannot be switched off")
    }
    let args: Vec<String> = std::env::args().collect();
    let option = |name: &str| args.iter().position(|a| a == name).and_then(|i| args.get(i + 1));
    let role = match args.get(1).map(|a| &a[..]) {
        Some("I") if args.len() > 2 => Role::Initiator,
        Some("R") if args.len() > 2 => Role::Responder,
        _ => stop("usage: ekex I|R parameter-file [--keys file] [--unpaced] [--test-parameters]"),
    };
    let text = std::fs::read_to_string(&args[2]).unwrap_or_else(|_| stop("the parameter file cannot be read"));
    let par = Params::parse(&text).unwrap_or_else(|_| stop("the parameter file is not valid"));
    if !par.is_ekex() && !cfg!(feature = "testing") && !args.iter().any(|a| a == "--test-parameters") {
        stop("these are not the parameters of eKEX; --test-parameters runs them all the same")
    }
    let mut entropy: Box<dyn Entropy> = match option("--kat") {
        None => Box::new(SystemEntropy),
        #[cfg(feature = "testing")]
        Some(v) => Box::new(KnownAnswer(role, v.parse().unwrap())),
        #[cfg(not(feature = "testing"))]
        Some(_) => stop("--kat needs a build with the feature 'testing'"),
    };
    let file = |x: &dyn AsFd| File::from(x.as_fd().try_clone_to_owned().unwrap());
    let timing = Timing { patience: Duration::from_secs(600), paced: !args.iter().any(|a| a == "--unpaced") };
    let start = std::time::Instant::now();
    let (keys, r) = exchange(role, &par, &mut *entropy, file(&std::io::stdin()), file(&std::io::stdout()), timing);
    eprintln!(
        "{} {BACKEND}: {} runs, {} kept, {} batches, {} key-hash calls, {} communication rounds, {} records sent ({} late), {} + {} bytes, 2^{:.2} multiply-adds, {:.1} CPU s, {:.1} s, {:.1} MB",
        args[1], r.runs, r.kept, r.batches, r.calls, r.rounds, r.records, r.late, r.bytes[0], r.bytes[1], (r.products as f64).log2(), r.usage.0, start.elapsed().as_secs_f64(), r.usage.1 as f64 / 1e6
    );
    let hex = |x: &[u8]| x.iter().map(|b| format!("{b:02x}")).collect::<String>();
    let line = keys.as_ref().map_or("no key".into(), |k| [k.aead(Role::Initiator), k.aead(Role::Responder)].map(hex).join(" "));
    if let Some(v) = option("--kat") {
        let name = args[2].rsplit('/').next().unwrap();
        eprintln!("{name} {v} {} {} {} {} {} {} {line}", r.runs, r.batches, r.bytes[0], r.bytes[1], hex(&r.digests[0]), hex(&r.digests[1]));
    }
    if let Err(e) = keys {
        stop(&format!("{e:?}"))
    }
    if let Some(path) = option("--keys") {
        let written = File::options().write(true).create_new(true).mode(0o600).open(path).and_then(|mut f| writeln!(f, "{line}"));
        written.unwrap_or_else(|_| stop("the key file cannot be written"));
    }
}
