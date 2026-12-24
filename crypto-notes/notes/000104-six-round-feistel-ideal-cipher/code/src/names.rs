//! Readable names for words, used only to print traces.
use crate::word::*;
use std::cell::RefCell;

#[derive(Default)]
pub struct Names {
    list: Vec<(String, W)>,
    fresh: usize,
}
thread_local! { static NAMES: RefCell<Option<Names>> = RefCell::new(None); }

pub fn start() {
    NAMES.with(|n| *n.borrow_mut() = Some(Names::default()))
}
pub fn stop() {
    NAMES.with(|n| *n.borrow_mut() = None)
}
pub fn pause() -> Option<Names> {
    NAMES.with(|n| n.borrow_mut().take())
}
pub fn resume(x: Option<Names>) {
    NAMES.with(|n| *n.borrow_mut() = x)
}
pub fn on() -> bool {
    NAMES.with(|n| n.borrow().is_some())
}
pub fn give(name: &str, w: W) {
    NAMES.with(|n| {
        if let Some(n) = n.borrow_mut().as_mut() {
            if let Some(e) = n.list.iter_mut().find(|e| e.1 == w) {
                if e.0.starts_with('w') {
                    println!("      (the word {} is now called {})", e.0, name);
                    e.0 = name.into()
                }
            } else {
                n.list.push((name.into(), w))
            }
        }
    })
}
/// Writes w as a sum of at most four named words, or gives it a new name.
pub fn show(w: W) -> String {
    if w.is_zero() {
        return "0".into();
    }
    NAMES.with(|n| {
        let mut b = n.borrow_mut();
        let n = b.as_mut().unwrap();
        let l = &n.list;
        let mut one: Map<u64, usize> = Map::default();
        for (i, e) in l.iter().enumerate().rev() {
            one.insert(e.1.fp(), i);
        }
        let f = w.fp();
        let join = |mut v: Vec<usize>| {
            v.sort();
            v.iter().map(|&i| l[i].0.clone()).collect::<Vec<_>>().join("+")
        };
        if let Some(&i) = one.get(&f) {
            return join(vec![i]);
        }
        for a in 0..l.len() {
            if let Some(&i) = one.get(&(f ^ l[a].1.fp())) {
                return join(vec![a, i]);
            }
        }
        for a in 0..l.len() {
            for b in 0..a {
                if let Some(&i) = one.get(&(f ^ l[a].1.fp() ^ l[b].1.fp())) {
                    return join(vec![a, b, i]);
                }
            }
        }
        if l.len() < 150 {
            for a in 0..l.len() {
                for b in 0..a {
                    for c in 0..b {
                        if let Some(&i) = one.get(&(f ^ l[a].1.fp() ^ l[b].1.fp() ^ l[c].1.fp())) {
                            return join(vec![a, b, c, i]);
                        }
                    }
                }
            }
        }
        n.fresh += 1;
        let s = format!("w{}", n.fresh);
        n.list.push((s.clone(), w));
        s
    })
}
