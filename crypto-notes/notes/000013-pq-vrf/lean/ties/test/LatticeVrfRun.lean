import Replay
import Standards.Fips180.Fast
import Faster
import VrfRefine.LatticeVrf.Statement.Shake
/-! LatticeVrfRun FILE [NAME]: plays vectors of lattice-vrf on its translation, with the translated hash module as the outside calls.
A file holds one key and then cases. -/
open Aeneas Aeneas.Std lattice_vrf Replay
attribute [local instance] VrfRefine.LatticeVrf.crate

/-- SHA-256 of note 000014, in which the vectors give long values. -/
def sha256 (b : ByteArray) : ByteArray :=
  let m := b.toList.map (·.toBitVec)
  if h : m.length < 2 ^ 61 then ⟨(Standards.Fips180.SHA256.bytes m h).toArray.map .ofBitVec⟩ else .empty
/-- The digest of the numbers' decimal forms, joined by commas. -/
def digest (l : List Int) : ByteArray := sha256 (",".intercalate (l.map toString)).toUTF8
def flat {ty n} (v : List (Std.Array (IScalar ty) n)) : List Int := v.flatMap fun p => p.val.map (·.val)
def step : prove.Dropped → String | .Walk => "walk" | .Bound => "bound" | .Guard => "guard" | .Code => "code"
def refusal : error.Error → String
  | .KeyLength => "KeyLength" | .KeyRange => "KeyRange" | .ProofLength => "ProofLength" | .UnclearClaim => "UnclearClaim"
  | .BodyEncoding => "BodyEncoding" | .ChallengeMismatch => "ChallengeMismatch" | .ProvingFailed => "ProvingFailed"

def parts (seed : Std.Array U8 32#usize) : Play Unit := do
  let _ ← input "parts"
  expect "table" (digest (tables.C_TAILS.val.map (·.val)))
  expect "table" (digest (tables.Z_TAILS.val.map (·.val)))
  expect "table" (digest (tables.C_TABLE.val.map (·.val)))
  expect "table" (digest (tables.Z_TABLE.val.map (·.val)))
  for i in [0:6] do expect "matrix" (digest (flat (← call (keys.shared_entries (usize i))).val))
  let s ← call (keys.Secrets.new seed)
  for v in s.s.val do expect "secret" (digest (flat v.val))
  for v in s.e.val do expect "noise" (digest (flat v.val))
variable [Cache]
def evaluates (k : keys.SecretKey) : Play Unit := do
  let x ← input "evaluate input"
  expect "output" (ofArray (← call (function.SecretKey.evaluate k (slice x) >>= function.Output.as_bytes)))
def proves (k : keys.SecretKey) : Play Unit := do
  let x ← input "prove input"
  let (p, dropped) ← call (prove.SecretKey.prove_observed k (slice x) (array _ (← input "randomness")) (.new _))
  expect "dropped" (",".intercalate (dropped.val.map step)).toUTF8
  expect "proved" (ofVec (← call (← unwrap "prove" p).to_bytes))
/-- The verdict is the output, or else the name of the error. -/
def verifies (k : core.result.Result keys.PublicKey error.Error) : Play Unit := do
  let x ← input "verify input"
  let r ← match ← call (verify.Proof.from_bytes (slice (← input "proof"))), k with
    | .Err e, _ | _, .Err e => pure (.Err e)
    | .Ok p, .Ok k => call (verify.PublicKey.verify k (slice x) p)
  expect "verdict" (← match r with | .Ok y => ofArray <$> call y.as_bytes | .Err e => pure (refusal e).toUTF8)
omit [Cache] in
def main := play do
  let shared ← call keys.expand_shared
  let _ : Cache := ⟨fun i => shared.index_usize i⟩
  let seed := array _ (← input "seed")
  let secret ← call (keys.SecretKey.from_seed seed)
  let made := ofSlice (← call (secret.public_key >>= keys.PublicKey.as_bytes))
  let place := (← input "patch place").foldl (fun n x => 256 * n + x.toNat) 0
  let patch ← input "patch"
  let made := patch.copySlice 0 made place patch.size
  let made := made.set! 0 (made[0]! ^^^ (← input "key mask")[0]!)
  if (← get).lines.head?.map (·.1) = some "key digest" then expect "key digest" (sha256 made)
  let parsed ← call (keys.PublicKey.from_bytes (slice made))
  for _ in (← get).lines do
    match (← get).lines.head?.map (·.1) with
    | some "parts" => parts seed
    | some "evaluate input" => evaluates secret
    | some "prove input" => proves secret
    | some "verify input" => verifies parsed
    | some label => throw s!"no case begins with {label}"
    | none => break
