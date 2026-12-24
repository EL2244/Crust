//! Errors. Only a test build keeps the reason.
use std::fmt;

/// Why a call failed.
#[allow(missing_docs)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abort {
    Short,
    Long,
    Invalid,
    Stop,
    Panic,
}

/// The call ended without a key. In a release build the value is empty.
pub struct Error {
    #[cfg(feature = "testing")]
    why: Abort,
}
impl From<Abort> for Error {
    fn from(_why: Abort) -> Error {
        Error {
            #[cfg(feature = "testing")]
            why: _why,
        }
    }
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str("no key")
    }
}
impl fmt::Debug for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str("no key")
    }
}
impl std::error::Error for Error {}

pub(crate) fn need(ok: bool, or: Abort) -> Result<(), Abort> {
    ok.then_some(()).ok_or(or)
}

#[cfg(feature = "testing")]
impl Error {
    /// The reason.
    pub fn why(&self) -> Abort {
        self.why
    }
}
