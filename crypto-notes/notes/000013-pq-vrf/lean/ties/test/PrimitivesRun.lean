import Replay
import VrfRust.Primitives.Funs
/-! PrimitivesRun FILE [NAME]: plays the known answers of vrf-primitives on its translation, with clones and calls beyond their sizes. -/
open Aeneas Aeneas.Std vrf_primitives Replay

def number (b : ByteArray) : Nat := b.toList.foldr (fun x n => x.toNat + 256 * n) 0
def block (b : ByteArray) : U128 := ⟨BitVec.ofNat 128 (number b)⟩
def little (n x : Nat) : ByteArray := ⟨Array.ofFn (n := n) fun i => (x / 256 ^ i.val).toUInt8⟩
/-- Stops the play unless the call panics. -/
def refused {α} (r : Result α) : Play Unit := match run r with | .error "panic" => pure () | _ => throw "no panic"
def shake (start : Result keccak.Xof) (label : String) : Play Unit := do
  let m ← input s!"{label} message"
  let x ← call (do let x ← start; let x ← x.absorb (slice (m.extract 0 3)); let x ← keccak.Xof.Insts.CoreCloneClone.clone x; x.with (slice (m.extract 3 m.size)))
  let (b, s) ← call (do let s ← x.finish; s.byte)
  let (rest, _) ← call (keccak.Stream.read 299#usize s)
  expect s!"{label} output" (bytes [b] ++ ofArray rest)
def eight : Play Unit := do
  let P := keccak8.Portable.Insts.Vrf_primitivesKeccak8Permute
  let m ← input "eight message"
  let mut x ← call keccak8.Xof8.shake128
  for i in [0:m.size / 64] do x ← call (keccak8.Xof8.absorb_stripe P x (array _ (m.extract (64 * i) (64 * i + 64))))
  x ← call (keccak8.Xof8.Insts.CoreCloneClone.clone x)
  refused (x.finish_with (.repeat _ (word 0)) keccak8.STREAMS)
  let mut s ← call (x.finish_with (.repeat _ (word 0xabcdef)) (usize 2))
  let mut out := ByteArray.empty
  for _ in [0:23] do
    let (b, t) ← call (keccak8.Stream8.squeeze_stripe P s)
    (s, out) := (t, out ++ ofArray b)
  expect "eight output" out
def ciphers : Play Unit := do
  let I := U128.Insts.Vrf_primitivesAesBlock
  let k ← input "aes key"
  let x := block (← input "aes block")
  let (low, high) := (block (k.extract 0 16), block (k.extract 16 32))
  expect "aes128" (little 16 (← call (do let c ← aes.aes128 I low; c.encrypt I x)).val)
  let c ← call (aes.aes256 I low high >>= aes.Aes.Insts.CoreCloneClone.clone core.clone.CloneU128)
  refused (c.encrypt_parallel I (.repeat 9#usize x))
  refused (I.round (sliceOf (.replicate 9 x)) x)
  let out ← call (c.fill I x (sliceOf (.replicate 11 x)))
  expect "aes256 counters" (out.val.foldl (fun b y => b ++ little 16 y.val) .empty)
def products : Play Unit := do
  let a ← input "left"
  let b ← input "right"
  expect "clmul" (little 16 (← call (field.clmul (word (number a)) (word (number b)))).val)
  expect "product" (little 16 (← call (field.mul (block a) (block b))).val)
def rounds : Play Unit := do
  let I := U64.Insts.Vrf_primitivesAsconLane
  let b ← input "ascon state"
  let lane i := word (number (b.extract (8 * i) (8 * i + 8)))
  let show' (s : ascon.State U64) := s.val.foldl (fun b y => b ++ little 8 y.val) ByteArray.empty
  let s ← call (ascon.State.Insts.CoreCloneClone.clone core.clone.CloneU64 (.make 5#usize [lane 0, lane 1, lane 2, lane 3, lane 4]))
  refused (ascon.round_constant ascon.ROUNDS)
  refused (ascon.State.forwards I s (usize 0) (usize 13))
  refused (ascon.State.backwards I s (usize 0) (usize 13))
  expect "ascon forwards" (show' (← call (ascon.State.forwards I s (usize 0) ascon.ROUNDS)))
  expect "ascon backwards" (show' (← call (ascon.State.backwards I s (usize 3) (usize 11))))
def main := play do
  shake keccak.Xof.shake128 "shake128"; shake keccak.Xof.shake256 "shake256"; eight; ciphers; products; rounds
