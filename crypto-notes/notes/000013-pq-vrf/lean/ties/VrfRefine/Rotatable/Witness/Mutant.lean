import VrfRefine.Rotatable.Statement
/-! # The verifier in three parts, and a verifier that lacks a check -/
noncomputable section
namespace VrfRefine.Rotatable.Witness
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)

/-- The checks that need no hash. They give the nodes of the opening and Δ. -/
def front (expected : vole.proof.Shape) (proof : vole.proof.Proof) : Result (Option (alloc.vec.Vec Usize × arch.poly.Gf128)) :=
  if proof.shape.witness_bits != expected.witness_bits then ok none else
  if proof.shape.pads != expected.pads then ok none else do
    let copath ← vole.tree.copath proof.challenge
    if alloc.vec.Vec.len copath > vole.params.MAX_OPENED_SEEDS then ok none else do
      let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U128) proof.seeds { start := alloc.vec.Vec.len copath }
      let blank ← vole.all_zero s
      if blank then do
        let delta ← vole.gadget.lift proof.challenge
        let zero ← field.gf128.Gf128.is_zero delta
        if zero then ok none else ok (some (copath, delta))
      else ok none
variable [X : Ext] {T : Type} (I : vole.Relation T arch.poly.Gf128) (relation : T) (proof : vole.proof.Proof)
/-- The replay, up to the third hash. -/
def replay (copath : alloc.vec.Vec Usize) (delta : arch.poly.Gf128) : Result (Array U8 32#usize) := do
  let tree ← vole.tree.grow proof.salt copath.deref proof.seeds.deref
  let expansion ← vole.expansion.Expansion.new proof.shape proof.salt tree.deref proof.challenge
  let expansion ← vole.expansion.Expansion.correct expansion proof.challenge proof.hidden_commitments.deref proof.corrections.deref
  let shares ← vole.verify_loop0 proof ⟨0#usize, vole.gadget.PRODUCTS⟩ proof.garbled expansion (alloc.vec.Vec.new _)
  let tags ← vole.expansion.Expansion.tags expansion shares.deref
  let layout ← vole.proof.Shape.layout proof.shape
  let corrections ← alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec core.clone.CloneU64) proof.corrections
  let garbled ← alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec core.clone.CloneU64) proof.garbled
  let first ← I.first_hash relation { salt := proof.salt, layout, commitments := expansion.commitments, corrections, garbled }
  let intercepts ← vole.line_check first tags.deref
  let intercepts ← vole.verify_loop1 ⟨0#usize, vole.params.CHECKS⟩ proof.line_slopes delta intercepts
  let second ← vole.second_hash first proof.line_slopes.deref intercepts.deref
  let z ← field.gf128.Gf128.invert delta
  let committed ← vole.verify_loop2 ⟨0#usize, tags.len⟩ tags z (alloc.vec.Vec.new _)
  let (transcript, batched) ← vole.batch arch.poly.Gf128.Insts.Rotatable_vrfVoleRingRing I relation second proof.messages.deref
    committed.deref
  let constant ← arch.poly.Gf128.mul batched delta
  let constant ← vole.verify_loop3 proof ⟨0#usize, vole.params.BLINDERS⟩ proof.coefficients delta tags constant
  let polynomial ← alloc.vec.Vec.push (alloc.vec.Vec.new _) constant
  let polynomial ← alloc.vec.Vec.extend_from_slice arch.poly.Gf128.Insts.CoreCloneClone polynomial proof.coefficients.deref
  let numbers ← vole.numbers polynomial.deref
  hash.third transcript numbers.deref
/-- A verifier with a given check of the last hash. -/
def verifyWith (ending : Array U128 2#usize → Result (core.result.Result Unit error.Error)) :
    Result (core.result.Result Unit error.Error) := do
  let expected ← I.shape relation
  let r ← front expected proof
  r.elim (ok (.Err .InvalidProof)) fun x => do
    let third ← replay I relation proof x.1 x.2
    let last ← hash.last third proof.counter
    ending last
def work (last : Array U128 2#usize) : Result (core.result.Result Unit error.Error) := do
  let w ← Array.index_usize last 1#usize
  let b ← vole.has_work w
  if b then ok (.Ok ()) else ok (.Err .InvalidProof)
def checks (challenge : U128) (last : Array U128 2#usize) : Result (core.result.Result Unit error.Error) := do
  let c ← Array.index_usize last 0#usize
  if c = challenge then work last else ok (.Err .InvalidProof)
/-- The crate compares the challenge and checks the work. -/
theorem verify_eq : vole.verify I relation proof = verifyWith I relation proof (checks proof.challenge) := by
  simp only [vole.verify, verifyWith, front, replay, checks, work, bind_assoc]
  refine bind_congr fun _ => ?_
  split; · simp
  split; · simp
  rw [bind_assoc]; refine bind_congr fun _ => ?_
  split; · simp
  rw [bind_assoc]; refine bind_congr fun _ => ?_
  rw [bind_assoc]; refine bind_congr fun _ => ?_
  split; swap; · simp
  rw [bind_assoc]; refine bind_congr fun _ => ?_
  rw [bind_assoc]; refine bind_congr fun _ => ?_
  split; · simp
  rw [bind_tc_ok, Option.elim_some]
  iterate 15 refine bind_congr fun _ => ?_
  rename_i x; obtain ⟨_, _⟩ := x
  simp only [Std.uncurry, bind_assoc]
/-- The mutant checks the work alone. -/
def mutant (pk : keys.PublicKey) (proof : direct.KeyProof) : Result (core.result.Result Unit error.Error) :=
  verifyWith (direct.Knowledge.Insts.Rotatable_vrfVoleRelation arch.poly.Gf128.Insts.Rotatable_vrfVoleRingRing) ⟨pk⟩ proof work
end VrfRefine.Rotatable.Witness
