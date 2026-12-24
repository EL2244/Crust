//! The adapter of code/taint/run.py. The pads are zero, so that the marks on a message come from the keys.

use super::*;
use crate::field::Gf128;
use crate::mark::*;
use crate::vole::Sender;
use crate::{operations, plant};
use std::sync::Mutex;

const SIZE: KeySize = KeySize::Bits136;

fn keys(inputs: &[u8]) -> [SecretKey; 2] {
    [0, 1].map(|i| SecretKey::from_bytes(SIZE, &[&inputs[17 * i..][..17], &[1 + i as u8; 16]].concat()).unwrap())
}
fn bits_of(odd: &SecretKey, even: &SecretKey) -> Vec<u64> {
    let mut key = bits::zeros(2 * SIZE.bits());
    bits::put_all(&mut key, 0, &odd.key.words, SIZE.bits());
    bits::put_all(&mut key, SIZE.bits(), &even.key.words, SIZE.bits());
    key
}

fn label(inputs: &[u8]) -> Vec<u8> {
    keys(inputs).map(|key| key.label("input").0).concat()
}
fn relabel(inputs: &[u8]) -> Vec<u8> {
    let [odd, even] = keys(inputs);
    let (old, new) = (release(odd.label("input")), release(even.label("input")));
    let relabelled = Rotator::new(&odd, &even).unwrap().relabel(&old);
    let bytes = std::hint::black_box(relabelled.0.to_vec());
    assert!(release(relabelled) == new && release(Rotator::new(&even, &odd).unwrap().relabel(&new)) == old);
    bytes
}
fn witness(inputs: &[u8]) -> Vec<u8> {
    let mut witness = bits::zeros(key_witness_bits(SIZE));
    keys(inputs)[0].put_witness(&mut witness, 0);
    vec![witness[witness.len() - 1] as u8]
}
/// The circuit and 2^15 rows. They are public, and are kept from one call to the next under the same keys.
fn statement(odd: &SecretKey, even: &SecretKey) -> &'static (Rotation, Rows) {
    static LAST: Mutex<Option<&(Rotation, Rows)>> = Mutex::new(None);
    let mut last = LAST.lock().unwrap();
    if !last.is_some_and(|(rotation, _)| rotation.odd == *odd.public_key() && rotation.even == *even.public_key()) {
        let labels = |key: &SecretKey| Vec::from_iter((0..1u32 << 15).map(|i| release(key.label(i.to_le_bytes()))));
        let rotation = Rotation::new(odd.public_key(), even.public_key()).unwrap();
        let rows = Shard::new(&rotation, &labels(odd), &labels(even)).unwrap().rows;
        *last = Some(Box::leak(Box::new((rotation, rows))));
    }
    last.unwrap()
}
fn sumcheck(inputs: &[u8]) -> Vec<u8> {
    let [odd, even] = keys(inputs);
    let (rotation, rows) = statement(&odd, &even);
    let mut sender = Sender::new([0; 32], vec![Gf128::zero(); shape(SIZE, 15).pads]);
    list::prove(&rotation.circuit, &mut Trace::new(&rotation.circuit), rows, &bits_of(&odd, &even), &mut sender);
    vec![sender.sent[0].bits() as u8, sender.sent[sender.sent.len() - 1].bits() as u8]
}
fn leak_values(inputs: &[u8]) -> Vec<u8> {
    let [odd, even] = keys(inputs);
    plant!(branch, old_label, label(inputs)[0]);
    plant!(branch, new_label, relabel(inputs)[0]);
    plant!(index, witness_byte, witness(inputs)[0]);
    plant!(index, top_of_mask, bits::Bit::of(&bits_of(&odd, &even), 0).mask() >> 56);
    Vec::new()
}
fn leak_messages(inputs: &[u8]) -> Vec<u8> {
    let messages = sumcheck(inputs);
    plant!(index, first_message, messages[0]);
    plant!(index, last_message, messages[1]);
    messages
}

operations! {
    label "Odd:17,Even:17",
    relabel "Odd:17,Even:17",
    witness "Odd:17,Even:17",
    sumcheck "Odd:17,Even:17",
    leak_values "Odd:17,Even:17",
    leak_messages "Odd:17,Even:17",
}
