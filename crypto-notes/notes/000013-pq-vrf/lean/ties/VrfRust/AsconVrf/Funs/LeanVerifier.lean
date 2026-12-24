-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrf.Types
import VrfRust.AsconVrf.Ext
import VrfRust.AsconVrf.Funs.AsconConstraints
import VrfRust.AsconVrf.Funs.LeanCrtMod
import VrfRust.AsconVrf.Funs.LeanDegreeCheck
import VrfRust.AsconVrf.Funs.LeanLineCheck
import VrfRust.AsconVrf.Funs.LeanMasks
import VrfRust.AsconVrf.Funs.LeanParams
import VrfRust.AsconVrf.Funs.LeanProof
import VrfRust.AsconVrf.Funs.LeanSalt
import VrfRust.AsconVrf.Funs.LeanTranscript
import VrfRust.AsconVrf.Funs.LeanVole
import VrfRust.AsconVrf.Funs.PrimitivesBits
import VrfRust.AsconVrf.Funs.PrimitivesField
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf

variable [X : Ext]

/-- [ascon_vrf::lean::verifier::verify]:
    Source: 'designs/d-symmetric/rust/src/lean/verifier.rs' -/
def _root_.ascon_vrf.lean.verifier.verify
  (statement : ascon.statement.Statement) (proof : lean.proof.Proof) :
  Result (core.result.Result Unit error.Error)
  := do
  let o ← lean.proof.Proof.challenge proof
  match o with
  | none => ok (core.result.Result.Err error.Error.MalformedChallenge)
  | some challenge =>
    let salt ← lean.salt.Salt.new proof.params statement
    let v ← lean.crt.lifts proof.params
    let s := alloc.vec.Vec.deref v
    let i ← lean.params.Challenge.bits challenge
    let i1 ← primitives.bits.combine s i
    let delta ← primitives.field.Gf128.new i1
    let vole ← lean.vole.Vole.reconstruct salt proof challenge
    let tags ← lean.vole.Vole.witness_tags vole proof.params
    let s1 := alloc.vec.Vec.deref vole.rows
    let a ← lean.proof.Proof.garbled proof
    let mask_tags ← lean.masks.evaluate proof.params salt s1 a challenge
    let s2 ← lean.proof.Proof.first_message proof
    let transcript ←
      lean.transcript.Transcript.first_message salt vole.digest s2
    let a1 ← lean.proof.Proof.slopes proof
    let s3 := alloc.vec.Vec.deref tags
    let lines ← lean.line_check.Lines.recover transcript a1 s3 mask_tags delta
    let transcript1 ←
      lean.transcript.Transcript.second_message transcript lines
    let constraints ← ascon.constraints.RoundConstraints.new statement
    let a2 ← lean.proof.Proof.coefficients proof
    let s4 := alloc.vec.Vec.deref tags
    let polynomial ←
      lean.degree_check.Polynomial.recover transcript1 constraints a2 s4
        mask_tags delta
    let puzzle ←
      lean.transcript.Transcript.third_message transcript1 proof.params
        polynomial
    let i2 ← lean.proof.Proof.counter proof
    let o1 ← lean.transcript.Puzzle.challenge puzzle i2
    match o1 with
    | none => ok (core.result.Result.Err error.Error.InvalidProof)
    | some found =>
      let i3 ← lean.params.Challenge.bits found
      let i4 ← lean.params.Challenge.bits challenge
      if i3 = i4
      then ok (core.result.Result.Ok ())
      else ok (core.result.Result.Err error.Error.InvalidProof)

end ascon_vrf
