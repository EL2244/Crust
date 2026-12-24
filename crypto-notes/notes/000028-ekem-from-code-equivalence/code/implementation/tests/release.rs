//! Runs the program ekem, built without the feature `testing`, on inputs that it must refuse.
#![cfg(not(feature = "testing"))]
use std::io::Write;
use std::process::{Command, Stdio};

const EKEM: &str = env!("CARGO_BIN_EXE_ekem");
/// Returns the error output. The program must fail and write nothing to standard output.
fn refused(args: &[&str], input: &[u8]) -> String {
    let mut c = Command::new(EKEM);
    let mut p = c
        .args(args)
        .current_dir(env!("CARGO_TARGET_TMPDIR"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let _ = p.stdin.take().unwrap().write_all(input);
    let out = p.wait_with_output().unwrap();
    assert!(out.status.code() == Some(1) && out.stdout.is_empty());
    String::from_utf8(out.stderr).unwrap()
}
#[test]
fn refuses_bad_calls() {
    for args in [&["keygen", "37", "30", "4", "4", "k"][..], &["other", "k"], &["decaps", "k"], &["decaps", "k", "k"], &[]] {
        assert!(refused(args, b"").contains("usage"))
    }
    assert!(refused(&["encaps", "k", EKEM], b"").contains("32 bytes") && refused(&["decaps", "k", EKEM], b"") == "ERROR: no key\n")
}
#[test]
fn removes_an_old_shared_key_and_nothing_else() {
    let key = concat!(env!("CARGO_TARGET_TMPDIR"), "/old");
    std::fs::write(key, [b'0'; 129]).unwrap();
    assert!(refused(&["encaps", key], &[1; 99]) == "ERROR: no key\n" && !std::fs::exists(key).unwrap());
    for (call, old) in [("keygen", &[0; 129][..]), ("encaps", &[0; 32]), ("encaps", &[0; 130])] {
        std::fs::write(key, old).unwrap();
        assert!(refused(&[call, key], b"").contains("key file exists") && std::fs::exists(key).unwrap())
    }
}
#[test]
fn holds_no_test_switch() {
    let program = std::fs::read(EKEM).unwrap();
    assert!(["SEED", "BYTE", "LEAK", "OPEN", "SLAC"].iter().all(|word| !program.windows(4).any(|x| x == word.as_bytes())))
}
