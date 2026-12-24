//! The release program. A failed call gives no reason.
mod common;

fn main() {
    std::panic::set_hook(Box::new(|_| ()));
    let a: Vec<_> = std::env::args().collect();
    common::end(match a.get(1) {
        _ if cfg!(feature = "testing") => Err("this copy was built with the feature 'testing'".into()),
        Some(call) => common::run(call, ekem::Params::ekem(), &a[2..], |e| e.to_string()),
        None => Err(common::USAGE.into()),
    })
}
