//! Threads that serve one call of the crate.
use super::{scrubbed, wipe};
use core::cell::Cell;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::sync::{Condvar, Mutex};
use std::thread::{available_parallelism, panicking, Builder};

/// Work that several threads may run at once, the number of helpers inside it, and whether one of them panicked.
struct Work<'a>(&'a (dyn Fn() + Sync), AtomicUsize, AtomicBool);
#[derive(Default)]
struct Crew {
    /// Work on offer, the oldest first; none once the call ends.
    open: Mutex<Option<Vec<&'static Work<'static>>>>,
    news: Condvar,
    /// Counts the changes that a helper waits for, so that it can watch for them without the lock.
    count: AtomicUsize,
    threads: usize,
}
thread_local!(static CREW: Cell<Option<&'static Crew>> = const { Cell::new(None) });
struct Last<F: FnMut()>(F);
impl<F: FnMut()> Drop for Last<F> {
    fn drop(&mut self) {
        self.0()
    }
}
/// Turns of a loop, some tens of microseconds, after which a thread that waits gives up its processor.
const SPIN: usize = 1 << 11;

impl Crew {
    /// Needs the lock.
    fn tell(&self) {
        self.count.fetch_add(1, SeqCst);
        self.news.notify_all();
    }
    fn withdraw(&self, work: &Work) {
        self.open.lock().unwrap().iter_mut().for_each(|o| o.retain(|x| !core::ptr::addr_eq(*x, work)));
    }
    fn help(&self) {
        let mut open = self.open.lock().unwrap();
        while let Some(list) = &*open {
            if let Some(&work) = list.first() {
                work.1.fetch_add(1, SeqCst);
                drop(open);
                let _leave = Last(|| {
                    self.withdraw(work);
                    work.2.fetch_or(panicking(), SeqCst);
                    work.1.fetch_sub(1, SeqCst);
                });
                work.0();
            } else {
                let seen = self.count.load(SeqCst);
                drop(open);
                (0..SPIN).take_while(|_| self.count.load(SeqCst) == seen).for_each(|_| core::hint::spin_loop());
                drop(self.news.wait_while(self.open.lock().unwrap(), |_| self.count.load(SeqCst) == seen));
            }
            open = self.open.lock().unwrap();
        }
    }
}

/// Runs `f` with helpers at hand, so that there are `threads` threads at most. Their stacks are wiped at the end.
/// A helper that cannot start is left out.
pub(crate) fn crew<R>(threads: usize, f: impl FnOnce() -> R) -> R {
    // The records of threads go to the heap with their padding, which must not hold what an earlier step left on the stack.
    #[inline(never)]
    fn clear() {
        wipe(&mut [0u64; 1024])
    }
    if threads < 2 || hands() > 1 {
        return f();
    }
    clear();
    let crew = Crew { open: Mutex::new(Some(Vec::with_capacity(8))), threads, ..Crew::default() };
    // SAFETY: the reference is held by the helpers, which end with the scope, and by this thread until `_end` drops.
    let crew: &'static Crew = unsafe { &*(&raw const crew) };
    std::thread::scope(|scope| {
        let _end = Last(|| {
            CREW.set(None);
            let mut open = crew.open.lock().unwrap();
            *open = None;
            crew.tell();
        });
        #[cfg(test)]
        let bare = crate::tests::kem::bare();
        let help = move || {
            CREW.set(Some(crew));
            let all = || scrubbed(|| crew.help());
            #[cfg(test)]
            let all = || crate::tests::kem::wiping(bare, || crate::tests::kem::clean(all));
            all()
        };
        // the first helper starts the others
        let first = Builder::new().spawn_scoped(scope, move || {
            (2..threads).for_each(|_| drop(Builder::new().spawn_scoped(scope, help)));
            help()
        });
        CREW.set(first.is_ok().then_some(crew));
        f()
    })
}
/// The number of threads in the crew of this thread.
pub(crate) fn hands() -> usize {
    CREW.get().map_or(1, |c| c.threads)
}
/// The processors at hand, or 64 if not known. The answer, which is slow as it reads quotas, is kept while this thread may run on as many processors as before.
pub(crate) fn processors() -> usize {
    static KNOWN: AtomicUsize = AtomicUsize::new(0);
    #[allow(unused_mut)]
    let mut set = [0u64; 16];
    #[cfg(target_os = "linux")]
    {
        extern "C" {
            fn sched_getaffinity(thread: i32, n: usize, set: *mut u64) -> i32;
        }
        // SAFETY: the call writes at most the given number of bytes.
        unsafe { sched_getaffinity(0, size_of_val(&set), set.as_mut_ptr()) };
    }
    let (key, mut known) = (1 + set.iter().map(|x| x.count_ones() as usize).sum::<usize>(), KNOWN.load(SeqCst));
    if known / 128 != key {
        known = key * 128 + available_parallelism().map_or(64, |n| n.get().min(64));
        KNOWN.store(known, SeqCst);
    }
    known % 128
}
/// Runs `mine` and then `shared`. Helpers that are free run `shared` too, from now on and until one run of it has ended. Returns when all have left it.
pub(crate) fn offer<R>(shared: &(dyn Fn() + Sync), mine: impl FnOnce() -> R) -> R {
    let (work, crew) = (Work(shared, AtomicUsize::new(0), AtomicBool::new(false)), CREW.get());
    let end = Last(|| {
        crew.iter().for_each(|c| c.withdraw(&work));
        for n in (0..).take_while(|_| work.1.load(SeqCst) > 0) {
            if n < SPIN {
                core::hint::spin_loop()
            } else {
                std::thread::yield_now()
            }
        }
    });
    if let Some(crew) = crew {
        // SAFETY: a helper takes the reference from the list and counts itself in under one lock, and counts itself out after its last use.
        // `end` takes it off the list and waits for the count to fall to zero, also in a panic.
        let work = unsafe { core::mem::transmute::<&Work, &'static Work<'static>>(&work) };
        let mut open = crew.open.lock().unwrap();
        open.iter_mut().for_each(|o| o.push(work));
        crew.tell();
    }
    let r = mine();
    shared();
    drop(end);
    assert!(!work.2.load(SeqCst));
    r
}
