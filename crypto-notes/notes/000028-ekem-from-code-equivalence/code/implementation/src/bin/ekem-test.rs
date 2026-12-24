//! The test program: ekem-test CALL p n w kappa FILES. README.md describes the environment variables SEED, BYTE, SLACK, LEAK and OPEN.
mod common;

fn main() {
    let a: Vec<_> = std::env::args().collect();
    if a.len() < 6 {
        common::end(Err("usage: ekem-test CALL p n w kappa FILES".into()))
    }
    let switch = |name| std::env::var(name).ok().map(|x| x.parse::<usize>().unwrap());
    let [p, n, w, ka] = [2, 3, 4, 5].map(|i| a[i].parse().unwrap());
    let size = [p, n, w, ka, switch("BYTE").unwrap_or(252), switch("SLACK").unwrap_or(4096)];
    let par = ekem::Params::toy(size, switch("SEED").map(|x| x as u64), switch("LEAK") == Some(1)).with(switch("OPEN").map(|x| x as u8));
    common::end(common::run(&a[1], par, &a[6..], |e| format!("{:?}", e.why())))
}
