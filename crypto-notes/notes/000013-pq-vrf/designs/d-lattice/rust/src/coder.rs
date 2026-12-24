//! The entropy coder (SPEC.md §6): range asymmetric numeral systems, on a single big integer.
//!
//! The integer is never renormalised, so reading and writing are exact inverses and each list of
//! symbols has one encoding. The coder sees only public data, and does not take constant time.

use crate::params::BODY_BYTES;
use crate::tables::HINT_FREQUENCIES;

/// The sum of a table's frequencies, which is also the base of the integer's digits.
pub const TOTAL: u32 = 65_536;

/// The number of digits in a body.
const DIGITS: usize = 426;
const _: () = assert!(2 * DIGITS == BODY_BYTES);

/// The table of a hint. Like every table here, it lists F(s) for each symbol, and then [`TOTAL`].
pub fn hint_table(bucket: usize) -> [u32; 3] {
    [0, TOTAL - HINT_FREQUENCIES[bucket], TOTAL]
}

/// Reads symbols from a body.
pub struct Decoder {
    /// The integer in base 2¹⁶, with its least significant digit first. Reading never makes it grow.
    digits: [u16; DIGITS],
}

impl Decoder {
    pub fn new(body: &[u8; BODY_BYTES]) -> Self {
        let mut digits = [0; DIGITS];
        for i in 0..DIGITS {
            digits[i] = body[2 * i] as u16 + 256 * body[2 * i + 1] as u16;
        }
        Self { digits }
    }

    /// The number of the next symbol, counting from 0.
    pub fn read(&mut self, table: &[u32]) -> usize {
        let point = self.digits[0] as u32;
        let mut symbol = 0;
        while table[symbol + 1] <= point {
            symbol += 1;
        }
        let frequency = table[symbol + 1] - table[symbol];
        let mut carry = point - table[symbol];
        let mut next = [0; DIGITS];
        for i in 0..DIGITS - 1 {
            let sum = self.digits[i + 1] as u32 * frequency + carry;
            next[i] = sum as u16;
            carry = sum / TOTAL;
        }
        next[DIGITS - 1] = carry as u16;
        self.digits = next;
        symbol
    }

    /// Whether the integer has come back to zero, where the encoder began.
    pub fn is_exhausted(&self) -> bool {
        let mut all = 0;
        for i in 0..DIGITS {
            all |= self.digits[i];
        }
        all == 0
    }
}

/// F(s) and f(s) for one symbol.
#[derive(Clone, Copy)]
struct Interval {
    start: u32,
    frequency: u32,
}

/// Collects symbols in the order in which they will be read.
pub struct Encoder {
    symbols: Vec<Interval>,
}

impl Encoder {
    pub fn new() -> Self {
        Self { symbols: Vec::new() }
    }

    /// The symbol must be in the table.
    pub fn write(&mut self, table: &[u32], symbol: usize) {
        let start = table[symbol];
        let frequency = table[symbol + 1] - start;
        self.symbols.push(Interval { start, frequency });
    }

    /// The body, or `None` if the symbols do not fit.
    pub fn finish(&self) -> Option<[u8; BODY_BYTES]> {
        let mut digits = [0; DIGITS];
        let count = self.symbols.len();
        for i in 0..count {
            // The integer never shrinks, so it cannot come to fit again.
            if !prepend(&mut digits, self.symbols[count - 1 - i]) {
                return None;
            }
        }
        let mut body = [0; BODY_BYTES];
        for i in 0..DIGITS {
            body[2 * i] = digits[i] as u8;
            body[2 * i + 1] = (digits[i] / 256) as u8;
        }
        Some(body)
    }
}

/// Writes one symbol, and says whether the result fits.
fn prepend(digits: &mut [u16; DIGITS], symbol: Interval) -> bool {
    let mut remainder = digits[DIGITS - 1] as u32;
    if remainder >= symbol.frequency {
        return false;
    }
    let mut next = [0; DIGITS];
    for i in 1..DIGITS {
        let dividend = remainder * TOTAL + digits[DIGITS - 1 - i] as u32;
        next[DIGITS - i] = (dividend / symbol.frequency) as u16;
        remainder = dividend % symbol.frequency;
    }
    next[0] = (symbol.start + remainder) as u16;
    *digits = next;
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::xof;
    use crate::tables::{C_TABLE, Z_TABLE};

    #[test]
    fn every_body_encodes_the_symbols_read_from_it() {
        let mut random = [0; BODY_BYTES];
        xof(0, &[]).fill(&mut random);
        for body in [random, [0; BODY_BYTES], [0xff; BODY_BYTES]] {
            let (mut decoder, mut encoder) = (Decoder::new(&body), Encoder::new());
            while !decoder.is_exhausted() {
                for table in [&C_TABLE[..], &Z_TABLE, &hint_table(0), &hint_table(31)] {
                    encoder.write(table, decoder.read(table));
                }
            }
            assert_eq!(encoder.finish(), Some(body));
        }
    }

    #[test]
    fn each_byte_keeps_the_decoder_from_being_exhausted() {
        assert!(Decoder::new(&[0; BODY_BYTES]).is_exhausted());
        for place in 0..BODY_BYTES {
            let mut body = [0; BODY_BYTES];
            body[place] = 1;
            assert!(!Decoder::new(&body).is_exhausted());
        }
    }

    #[test]
    fn one_symbol_too_many_overflows() {
        // The extreme symbols have frequency 1, so each takes a whole digit.
        let encode = |count| {
            let mut encoder = Encoder::new();
            (0..count).for_each(|_| encoder.write(&Z_TABLE, Z_TABLE.len() - 2));
            encoder.finish()
        };
        assert_eq!(encode(DIGITS), Some([0xff; BODY_BYTES]));
        assert_eq!(encode(DIGITS + 1), None);
    }

    #[test]
    fn a_symbol_fits_only_below_its_frequency() {
        for (top, fits) in [(99, true), (100, false)] {
            let mut digits = [0xffff; DIGITS];
            digits[DIGITS - 1] = top;
            assert_eq!(prepend(&mut digits, Interval { start: 5, frequency: 100 }), fits);
        }
    }
}
