import Replay
import VrfRefine.AsconRingHash.Statement.Crate
/-! AsconRingRun FILE [NAME]: plays the vectors of ascon-ring-vrf on its translation, with the hashes of its own module oracle.
Each record gives five results: public key, output, proof, the verdict on the recorded proof, and the verdicts on altered ones. -/
open Aeneas Aeneas.Std ascon_ring_vrf Replay
instance : Ext := VrfRefine.AsconRingHash.crate

/-- The generator of tests/common/mod.rs. -/
def testBytes (seed len : Nat) : ByteArray := Id.run do
  let mut (s, b) := (seed.toUInt64, ByteArray.empty)
  for _ in [0:len] do
    s := s * 6364136223846793005 + 1442695040888963407
    b := b.push (s >>> 56).toUInt8
  return b
def key (i : Nat) := keys.SecretKey.from_bytes (array _ (testBytes i 20))
def text (label : String) : Play String := do
  let (_, value) :: _ := (← get).lines.dropWhile (·.1 ≠ label) | throw s!"no line {label}"
  return value
def same (label : String) (b : Bool) : Play Unit :=
  modify fun c => if b then { c with agree := c.agree + 1 } else { c with differ := label :: c.differ }
/-- The output, or the name of the error. -/
def verdict (s : proof.Statement) (b : ByteArray) : Play String := do
  let r ← call (proof.Proof.from_bytes (slice b) >>= fun | .Ok p => proof.Proof.verify p s | .Err e => .ok (.Err e))
  return match r with
    | .Ok y => hex (ofArray y) | .Err (.ProofLength _) => "length" | .Err .MalformedProof => "malformed"
    | .Err .InvalidProof => "invalid" | .Err _ => "other"
def alter (b : ByteArray) (i : Nat) (x : UInt8) := b.set! i (b[i]! ^^^ x)
def record (ring : ring.Ring) : Play Unit := do
  let suite := if (← text "suite") = "aes" then params.Suite.Aes else .Shake
  let k ← call (key (← text "member").toNat!)
  expect "public_key" (ofArray (← call (keys.SecretKey.public_key k >>= keys.PublicKey.to_bytes)))
  let (x, m, coins) := (← input "input", ← input "message", ← input "coins")
  let s : proof.Statement := ⟨suite, ring, slice x, slice m⟩
  let y ← text "output"
  expect "output" (ofArray (← call (keys.SecretKey.evaluate k (slice x))))
  let p := unhex (← text "proof")
  expect "proof" (ofArray (← call (proof.Proof.to_bytes (← must "prove" (keys.SecretKey.prove k s (array _ coins))))))
  same "verify" ((← verdict s p) = y)
  -- a short proof, padding after the corrections, a commitment of a hidden leaf, and a spare bit of the challenge
  same "altered" ([← verdict s (p.extract 0 4427), ← verdict s (alter p 1699 128), ← verdict s (alter p 4056 1),
    ← verdict s (alter p 4423 128)] = ["length", "malformed", "invalid", "invalid"])
def main := play do
  let mut l := #[]
  for i in [0:1024] do l := l.push (← call (key i >>= keys.SecretKey.public_key))
  let ring ← must "ring" (ring.Ring.new (sliceOf l.toList))
  for _ in (← get).lines.filter (·.1 = "member") do record ring
