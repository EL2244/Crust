//! The scheme itself, in safe code. No branch, loop bound or address here depends on a secret, but for outcomes marked public.
#![forbid(unsafe_code)]
pub(crate) mod code;
pub(crate) mod gather;
pub(crate) mod keccak;
pub(crate) mod kem;
pub(crate) mod lanes;
pub(crate) mod matrix;
pub(crate) mod products;
pub(crate) mod reg;
pub(crate) mod route;
pub(crate) mod sample;
pub(crate) mod tree;

use crate::sys::{hands, offer, Buf, Keep, Pod};
use crate::{Error, Memory};
use std::sync::Mutex;

/// Runs `f` on every part. This thread and its helpers, if any, take the parts in order as they become free. How the work is cut is public.
pub(crate) fn parallel<I: Iterator + Send>(parts: impl IntoIterator<IntoIter = I>, f: impl Fn(I::Item) + Sync) {
    let parts = Mutex::new(parts.into_iter().fuse());
    let next = || parts.lock().unwrap().next();
    offer(&|| core::iter::from_fn(next).for_each(&f), || ())
}
/// As `parallel`, and each thread works in a room of its own. Without helpers the rooms take turns.
pub(crate) fn share<R: Send, I: Iterator<Item: Send> + Send>(
    rooms: &mut [R],
    parts: impl IntoIterator<IntoIter = I>,
    f: impl Fn(&mut R, I::Item) + Sync,
) {
    let (parts, turns) = (Mutex::new(parts.into_iter().fuse().peekable()), if hands() > 1 { usize::MAX } else { 1 });
    assert!(!rooms.is_empty());
    while parts.lock().unwrap().peek().is_some() {
        parallel(&mut *rooms, |room| core::iter::from_fn(|| parts.lock().unwrap().next()).take(turns).for_each(|x| f(room, x)))
    }
}
/// Runs `a` here, and `b` on a helper, or afterwards if none came.
pub(crate) fn both<A, B: Send>(a: impl FnOnce() -> A, b: impl FnOnce() -> B + Send) -> (A, B) {
    let (b, out) = (Mutex::new(Some(b)), Mutex::new(None));
    let run = || {
        let b = b.lock().unwrap().take();
        b.into_iter().for_each(|b| *out.lock().unwrap() = Some(b()))
    };
    (offer(&run, a), out.into_inner().unwrap().unwrap())
}

/// Zeroed working memory for one step.
pub(crate) fn scratch<T: Pod>(n: usize, memory: Memory) -> Result<Buf<T>, Error> {
    Buf::new(n, memory, Keep::ZeroInChild)
}
