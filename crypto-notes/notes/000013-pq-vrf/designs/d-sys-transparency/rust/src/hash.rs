//! The design's hash H, with one function for each use, and the encoding of its arguments.
//!
//! The design does not fix an encoding. `ref.py` hashes Python's `repr` of a tuple with SHAKE256, and
//! [`Text`] reproduces that text so that proofs agree byte for byte. Integers are therefore hashed in
//! decimal, which is slow and **takes time that depends on their values**. A fixed-width encoding
//! would replace the methods of [`Text`].
//!
//! Field elements, digests and bit strings are hashed as little-endian integers.

use vrf_primitives::keccak::{Stream, Xof};

use crate::vole::First;

/// A 256-bit hash value.
pub type Digest = [u8; 32];
/// An element of the labels' field.
pub type Lanes = [u64; 5];

/// The factor α of a public key, before zero is replaced.
pub fn alpha(seed: u128, image: &Lanes) -> Lanes {
    let mut text = Text::new(b"('alpha', ");
    text.public_key(seed, image);
    read_lanes(text.finish())
}

/// The offset β of a public key.
pub fn beta(seed: u128, image: &Lanes) -> Lanes {
    let mut text = Text::new(b"('beta', ");
    text.public_key(seed, image);
    read_lanes(text.finish())
}

/// The hashed input u.
pub fn input(input: &[u8]) -> Lanes {
    let mut text = Text::new(b"('directory', ");
    text.byte_string(input);
    read_lanes(text.finish())
}

/// The point at which a public key evaluates E.
pub fn seed_point(seed: u128) -> Lanes {
    let mut text = Text::new(b"('K', ");
    text.number(seed);
    read_lanes(text.finish())
}

/// The seeds of a node's two children.
pub fn tree(salt: u128, node: usize, seed: u128) -> [u128; 2] {
    let mut text = Text::new(b"('tree', ");
    text.place(salt, node);
    text.number(seed);
    let mut stream = text.finish();
    let left = read_number(&mut stream);
    let right = read_number(&mut stream);
    [left, right]
}

/// A leaf's commitment, and the first words of its tape.
pub fn leaf(salt: u128, node: usize, seed: u128, words: usize) -> (Digest, Vec<u64>) {
    let mut text = Text::new(b"('leaf', ");
    text.place(salt, node);
    text.number(seed);
    let mut stream = text.finish();
    let commitment = stream.read::<32>();
    (commitment, read_words(stream, words))
}

/// The first words of the hash of a product's garbling label.
pub fn label(salt: u128, product: usize, label: &[u64], words: usize) -> Vec<u64> {
    let mut text = Text::new(b"('label', ");
    text.place(salt, product);
    text.decimal(label);
    read_words(text.finish(), words)
}

/// The first hash of a proof of knowledge of a key.
pub fn first_of_key(seed: u128, image: &Lanes, first: &First) -> Digest {
    let mut text = Text::new(b"(1, ");
    text.public_key(seed, image);
    text.first(first);
    text.finish().read::<32>()
}

/// The first hash of a direct proof, with the pairs of point and label.
pub fn first_of_lookup(seed: u128, image: &Lanes, pairs: &[[Lanes; 2]], first: &First) -> Digest {
    let mut text = Text::new(b"(1, (");
    text.public_key(seed, image);
    text.put(b", [");
    for i in 0..pairs.len() {
        text.separate(i);
        text.put(b"(");
        text.decimal(&pairs[i][0]);
        text.put(b", ");
        text.decimal(&pairs[i][1]);
        text.put(b")");
    }
    text.put(b"])");
    text.first(first);
    text.finish().read::<32>()
}

/// The first hash of a list proof, with the odd key and then the even key.
pub fn first_of_shard(
    seeds: &[u128; 2],
    images: &[Lanes; 2],
    circuit: &Digest,
    rows: &Digest,
    first: &First,
) -> Digest {
    let mut text = Text::new(b"(1, ([");
    text.public_key(seeds[0], &images[0]);
    text.put(b", ");
    text.public_key(seeds[1], &images[1]);
    text.put(b"], ");
    text.digest(circuit);
    text.put(b", ");
    text.byte_string(rows);
    text.put(b")");
    text.first(first);
    text.finish().read::<32>()
}

/// One entry of the line check's matrix.
pub fn line(first: &Digest, row: usize, column: usize) -> u128 {
    let mut text = Text::new(b"('R', ");
    text.digest(first);
    text.put(b", ");
    text.number(row as u128);
    text.put(b", ");
    text.number(column as u128);
    read_number(&mut text.finish())
}

pub fn second(first: &Digest, slopes: &[u128], intercepts: &[u128]) -> Digest {
    let mut text = Text::new(b"(2, ");
    text.digest(first);
    text.put(b", ");
    text.spread(slopes);
    text.put(b", ");
    text.spread(intercepts);
    text.finish().read::<32>()
}

/// The challenge that follows some padded messages, and the new transcript.
pub fn inner(transcript: &Digest, messages: &[u128]) -> (u128, Digest) {
    let mut text = Text::new(b"('inner', ");
    text.digest(transcript);
    text.put(b", (");
    for i in 0..messages.len() {
        text.separate(i);
        text.number(messages[i]);
    }
    if messages.len() == 1 {
        text.put(b",");
    }
    text.put(b")");
    let mut stream = text.finish();
    let challenge = read_number(&mut stream);
    (challenge, stream.read::<32>())
}

/// The weight of one constraint.
pub fn weight(transcript: &Digest, index: usize) -> u128 {
    let mut text = Text::new(b"('chi', ");
    text.digest(transcript);
    text.put(b", ");
    text.number(index as u128);
    read_number(&mut text.finish())
}

pub fn third(transcript: &Digest, polynomial: &[u128]) -> Digest {
    let mut text = Text::new(b"(3, ");
    text.digest(transcript);
    text.put(b", ");
    text.spread(polynomial);
    text.finish().read::<32>()
}

/// The last challenge for a counter, and the bits of its proof of work.
pub fn last(third: &Digest, counter: u32) -> [u128; 2] {
    let mut text = Text::new(b"(4, ");
    text.digest(third);
    text.put(b", ");
    text.number(counter as u128);
    let mut stream = text.finish();
    let challenge = read_number(&mut stream);
    let work = read_number(&mut stream);
    [challenge, work]
}

/// The digest of a circuit. A node is its kind, two operands and its depth.
pub fn circuit(nodes: &[[u32; 4]], outputs: &[u32]) -> Digest {
    let mut text = Text::new(b"([");
    for i in 0..nodes.len() {
        text.separate(i);
        text.put(b"(");
        text.small_numbers(&nodes[i]);
        text.put(b")");
    }
    text.put(b"], [");
    text.small_numbers(outputs);
    text.put(b"]");
    text.finish().read::<32>()
}

/// The digest of a list of rows, which is SHAKE128 of their bytes.
pub fn rows(rows: &[[u64; 10]]) -> Digest {
    let mut xof = Xof::shake128();
    for i in 0..rows.len() {
        let mut bytes = [0; 80];
        for j in 0..80 {
            bytes[j] = (rows[i][j / 8] >> (8 * (j % 8))) as u8;
        }
        xof.absorb(&bytes);
    }
    xof.finish().read::<32>()
}

fn read_number(stream: &mut Stream) -> u128 {
    u128::from_le_bytes(stream.read::<16>())
}

fn read_lanes(mut stream: Stream) -> Lanes {
    let mut lanes = [0; 5];
    for i in 0..5 {
        lanes[i] = u64::from_le_bytes(stream.read::<8>());
    }
    lanes
}

fn read_words(mut stream: Stream, count: usize) -> Vec<u64> {
    let mut words = Vec::with_capacity(count);
    for _ in 0..count {
        words.push(u64::from_le_bytes(stream.read::<8>()));
    }
    words
}

/// The text that Python prints for a tuple, as it is hashed.
struct Text {
    xof: Xof,
}

const DIGITS: usize = 9;
const BASE: u64 = 1_000_000_000;

impl Text {
    fn new(start: &[u8]) -> Self {
        let xof = Xof::shake256().with(start);
        Self { xof }
    }

    fn put(&mut self, text: &[u8]) {
        self.xof.absorb(text);
    }

    /// Closes the tuple.
    fn finish(self) -> Stream {
        self.xof.with(b")").finish()
    }

    /// What goes before item i of a list.
    fn separate(&mut self, i: usize) {
        if i > 0 {
            self.put(b", ");
        }
    }

    /// A little-endian integer in decimal.
    fn decimal(&mut self, words: &[u64]) {
        let limbs = to_limbs(words);
        let mut digits = vec![b'0'; DIGITS * (limbs.len() + 1)];
        for i in 0..limbs.len() {
            write_limb(&mut digits, DIGITS * (limbs.len() - i), limbs[i]);
        }
        let mut start = 0;
        while start + 1 < digits.len() && digits[start] == b'0' {
            start += 1;
        }
        self.put(&digits[start..]);
    }

    fn number(&mut self, number: u128) {
        self.decimal(&[number as u64, (number >> 64) as u64]);
    }

    fn small_numbers(&mut self, numbers: &[u32]) {
        for i in 0..numbers.len() {
            self.separate(i);
            self.decimal(&[numbers[i] as u64]);
        }
    }

    fn digest(&mut self, digest: &Digest) {
        let mut words = [0; 4];
        for i in 0..32 {
            words[i / 8] |= (digest[i] as u64) << (8 * (i % 8));
        }
        self.decimal(&words);
    }

    fn public_key(&mut self, seed: u128, image: &Lanes) {
        self.put(b"(");
        self.number(seed);
        self.put(b", ");
        self.decimal(image);
        self.put(b")");
    }

    /// The salt and a position, each with its comma.
    fn place(&mut self, salt: u128, position: usize) {
        self.number(salt);
        self.put(b", ");
        self.number(position as u128);
        self.put(b", ");
    }

    /// A list of field elements as `ref.py` holds them for arithmetic, with one bit in each byte.
    fn spread(&mut self, elements: &[u128]) {
        self.put(b"[");
        for i in 0..elements.len() {
            self.separate(i);
            let mut words = [0; 16];
            for bit in 0..128 {
                words[bit / 8] |= ((elements[i] >> bit) as u64 & 1) << (8 * (bit % 8));
            }
            self.decimal(&words);
        }
        self.put(b"]");
    }

    fn strings(&mut self, strings: &[Vec<u64>]) {
        self.put(b", [");
        for i in 0..strings.len() {
            self.separate(i);
            self.decimal(&strings[i]);
        }
        self.put(b"]");
    }

    fn first(&mut self, first: &First) {
        self.put(b", ");
        self.number(first.salt);
        self.put(b", [");
        for i in 0..9 {
            self.separate(i);
            self.put(b"(");
            self.number(first.layout[i][0] as u128);
            self.put(b", ");
            self.number(first.layout[i][1] as u128);
            self.put(b")");
        }
        self.put(b"], [");
        for i in 0..first.commitments.len() {
            self.separate(i);
            self.digest(&first.commitments[i]);
        }
        self.put(b"]");
        self.strings(&first.corrections);
        self.strings(&first.garbled);
    }

    /// A Python `bytes` object.
    fn byte_string(&mut self, bytes: &[u8]) {
        let (mut single, mut double) = (false, false);
        for i in 0..bytes.len() {
            single |= bytes[i] == b'\'';
            double |= bytes[i] == b'"';
        }
        let quote = if single && !double { b'"' } else { b'\'' };
        self.put(&[b'b', quote]);
        for i in 0..bytes.len() {
            self.escape(bytes[i], quote);
        }
        self.put(&[quote]);
    }

    fn escape(&mut self, byte: u8, quote: u8) {
        if byte == quote || byte == b'\\' {
            self.put(&[b'\\', byte]);
        } else if byte == b'\t' {
            self.put(b"\\t");
        } else if byte == b'\n' {
            self.put(b"\\n");
        } else if byte == b'\r' {
            self.put(b"\\r");
        } else if byte < 0x20 || byte >= 0x7f {
            self.put(&[b'\\', b'x', hex(byte >> 4), hex(byte & 15)]);
        } else {
            self.put(&[byte]);
        }
    }
}

fn hex(digit: u8) -> u8 {
    if digit < 10 {
        b'0' + digit
    } else {
        b'a' + (digit - 10)
    }
}

/// Horner's rule, 32 bits at a time, into little-endian limbs of nine digits.
fn to_limbs(words: &[u64]) -> Vec<u64> {
    let mut limbs = Vec::with_capacity(3 * words.len());
    for i in 0..words.len() {
        let word = words[words.len() - 1 - i];
        shift_in(&mut limbs, word >> 32);
        shift_in(&mut limbs, word & 0xffff_ffff);
    }
    limbs
}

/// Multiplies by 2^32 and adds `carry`, which is below 2^32.
#[inline]
fn shift_in(limbs: &mut Vec<u64>, mut carry: u64) {
    for i in 0..limbs.len() {
        carry += limbs[i] << 32;
        let limb = carry % BASE;
        limbs[i] = limb;
        carry /= BASE;
    }
    while carry > 0 {
        limbs.push(carry % BASE);
        carry /= BASE;
    }
}

/// Writes the nine digits of a limb from place `at` on, the highest first.
#[inline]
fn write_limb(digits: &mut [u8], at: usize, mut limb: u64) {
    for i in 0..DIGITS {
        digits[at + DIGITS - 1 - i] = b'0' + (limb % 10) as u8;
        limb /= 10;
    }
}

/// The first word of the hash of a name and a number.
#[cfg(test)]
pub fn test_word(name: &str, number: usize) -> u64 {
    let mut text = Text::new(format!("('{name}', ").as_bytes());
    text.number(number as u128);
    read_words(text.finish(), 1)[0]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[track_caller]
    fn assert_text(write: impl Fn(&mut Text), expected: &str) {
        let mut text = Text::new(b"");
        write(&mut text);
        let expected = Text::new(expected.as_bytes());
        assert_eq!(text.finish().read::<32>(), expected.finish().read::<32>());
    }

    #[test]
    fn integers() {
        for x in [0, 1, 999_999_999, 1_000_000_000, 10_u128.pow(27), u128::MAX] {
            assert_text(|text| text.number(x), &x.to_string());
        }
        assert_text(|text| text.decimal(&[]), "0");
        assert_text(|text| text.spread(&[0, 3]), "[0, 257]");
    }

    #[test]
    fn each_bit_of_a_position_is_hashed() {
        for i in 0..32 {
            assert_ne!(last(&[0; 32], 1 << i), last(&[0; 32], 0));
            assert_ne!(weight(&[0; 32], 1 << i), weight(&[0; 32], 0));
            assert_ne!(line(&[0; 32], 0, 1 << i), line(&[0; 32], 0, 0));
        }
    }

    #[test]
    fn byte_strings() {
        assert_text(|text| text.byte_string(b""), "b''");
        assert_text(|text| text.byte_string(b"'"), r#"b"'""#);
        assert_text(|text| text.byte_string(b"\""), r#"b'"'"#);
        assert_text(|text| text.byte_string(b"'\"\\\n\x7f"), r#"b'\'"\\\n\x7f'"#);
    }
}
