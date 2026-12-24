//! Reads the files that `generate.py` writes.

/// The bytes on the line `name = <hexadecimal>` of a file in this folder.
pub fn read(file: &str, name: &str) -> Vec<u8> {
    let path = format!("{}/tests/vectors/{file}", env!("CARGO_MANIFEST_DIR"));
    let text = std::fs::read_to_string(path).unwrap();
    let mut lines = text.lines().filter_map(|line| line.split_once(" = "));
    let (_, hex) = lines.find(|&(key, _)| key == name).unwrap();
    let byte = |i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap();
    (0..hex.len()).step_by(2).map(byte).collect()
}
