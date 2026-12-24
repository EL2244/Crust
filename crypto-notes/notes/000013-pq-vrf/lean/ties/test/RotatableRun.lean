import Replay
import VrfRefine.RotatableHash.Statement
/-! RotatableRun odd|even|verify|rotation FILE [NAME]: plays tests/reference.rs of rotatable-vrf on its two translations, joined. -/
open Aeneas Aeneas.Std rotatable_vrf Replay
attribute [local instance] VrfRefine.RotatableHash.crate

/-- The stream of generate.py. -/
def stream : rng.CryptoRng UInt64 where
  fill s b :=
    let (s, out) := (List.range b.val.length).foldl (init := (s, ByteArray.empty)) fun (s, out) _ =>
      let s := s * 6364136223846793005 + 1442695040888963407
      (s, out.push (s >>> 56).toUInt8)
    .ok (.Ok (), s, slice out)
def plain : core.convert.AsRef (Slice U8) (Slice U8) := ⟨.ok⟩
def tally (label : String) (good : Bool) : Play Unit :=
  modify fun c => if good then { c with agree := c.agree + 1 } else { c with differ := label :: c.differ }
/-- Compares bytes with a vector, and returns the vector. -/
def check (label : String) (got : ByteArray) : Play ByteArray := do
  let want ← input label
  tally label (got.data = want.data)
  return want
def accepts {α} : core.result.Result α error.Error → Bool | .Ok _ => true | .Err _ => false
def joined (l : List keys.Label) : ByteArray := l.foldl (fun b y => b ++ ofArray y) .empty
def inputs := [slice "alice@example.com".toUTF8, slice "o'brien".toUTF8, slice ⟨Array.ofFn (n := 256) (·.val.toUInt8)⟩]
/-- The verifiers, on the bytes of a key and of both proofs. -/
def verifies (size : ascon.KeySize) (pk π y π' : ByteArray) : Play Unit := do
  let pk ← must "public key" (keys.PublicKey.from_bytes size (slice pk))
  let π ← must "key proof" (direct.KeyProof.from_bytes size (slice π))
  tally "verify_knowledge" (accepts (← call (direct.PublicKey.verify_knowledge pk π)))
  let π' ← must "direct proof" (direct.DirectProof.from_bytes size (slice (y ++ π')))
  tally "verify" (match ← call (direct.PublicKey.verify plain pk (sliceOf inputs) π') with
    | .Ok l => (joined l.val).data = y.data | .Err _ => false)
def proves (size : ascon.KeySize) (parity : keys.Parity) (side : String) (seed : UInt64) : Play Unit := do
  let (sk, s) ← call (keys.SecretKey.generate stream size parity seed)
  let sk ← unwrap "generate" sk
  let pk ← check s!"{side}.public_key" (ofArray (← call sk.public.to_bytes))
  let again ← must "secret key" (keys.SecretKey.from_bytes size (← call sk.to_bytes).deref)
  tally "secret key" ((ofArray (← call again.public.to_bytes)).data = pk.data)
  let (π, s) ← call (direct.SecretKey.prove_knowledge stream sk s)
  let π ← check s!"{side}.key_proof" (ofVec (← call (← unwrap "prove_knowledge" π).to_bytes))
  let (π', _) ← call (direct.SecretKey.prove plain stream sk (sliceOf inputs) s)
  let π' := ofVec (← call (← unwrap "prove" π').to_bytes)
  let y ← check s!"{side}.labels" (π'.extract 0 120)
  tally "label" ((joined (← inputs.mapM fun x => call (keys.SecretKey.label plain sk x))).data = y.data)
  verifies size pk π y (← check s!"{side}.direct_proof" (π'.extract 120 π'.size))
def rotation' (size : ascon.KeySize) : Play Unit := do
  let old ← unwrap "generate" (← call (keys.SecretKey.generate stream size .Odd 1)).1
  let new ← unwrap "generate" (← call (keys.SecretKey.generate stream size .Even 0)).1
  let names := (List.range (2 ^ 18)).map fun i => slice ⟨Array.ofFn (n := 4) fun j => (i / 256 ^ j.val).toUInt8⟩
  let y ← names.mapM fun x => call (keys.SecretKey.label plain old x)
  let y' ← names.mapM fun x => call (keys.SecretKey.label plain new x)
  let r ← must "rotator" (rotation.Rotator.impl.new old new)
  tally "relabel" ((joined (← (y.take 1000).mapM fun a => call (r.relabel a))).data = (joined (y'.take 1000)).data)
  let (π, _, _) ← call (rotation.Rotator.prove stream r (sliceOf y) (sliceOf y') 2)
  let π ← check "rotation_proof" (ofVec (← call (← unwrap "prove" π).to_bytes))
  let π ← must "rotation proof" (rotation.RotationProof.from_bytes size (slice π))
  let a ← must "rotation" (rotation.Rotation.new old.public new.public)
  tally "audit" (accepts (← call (a.verify (sliceOf y) (sliceOf y') π)))
  tally "swapped rows" (!accepts (← call (a.verify (sliceOf y) (sliceOf (y'[1]! :: y'[0]! :: y'.drop 2)) π)))
def main (args : List String) : IO UInt32 :=
  let size : ascon.KeySize := if (args.getD 1 "").endsWith "136.txt" then .Bits136 else .Bits128
  (play · args.tail) <| match args.headD "" with
    | "odd" => proves size .Odd "odd" 1
    | "even" => proves size .Even "even" 0
    | "verify" => do verifies size (← input "odd.public_key") (← input "odd.key_proof") (← input "odd.labels") (← input "odd.direct_proof")
    | _ => rotation' size
