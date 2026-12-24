import VrfRefine.LatticeVrf.Proof.Verify
/-! # Constants, comparison and copying -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice Aeneas.Std.WP
open Common (Bytes)
theorem vec_same (v w : alloc.vec.Vec U8) : alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 v w ⦃ b => b = true ↔ v = w ⦄ := by
  have := slice_eq v.deref w.deref
  have e : alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 v w = ok (decide (v.val = w.val)) := by
    simpa [alloc.vec.partial_eq.PartialEqVec.eq, core.slice.cmp.PartialEqSlice.eq, UScalar.eq_equiv] using this
  rw [e, spec_ok]
  exact decide_eq_true_iff.trans ⟨alloc.vec.Vec.ext _ _, congrArg _⟩
theorem wide_same (x y : u256.U256) : u256.U256.Insts.CoreCmpPartialEqU256.eq x y ⦃ b => b = true ↔ x = y ⦄ := by
  cases x; cases y
  unfold u256.U256.Insts.CoreCmpPartialEqU256.eq
  split <;> simp_all
theorem centres_same (a b : Array u256.U256 4#usize) :
    core.array.equality.PartialEqArray.eq u256.U256.Insts.CoreCmpPartialEqU256 a b ⦃ r => r = true ↔ a = b ⦄ := by
  have := core.slice.cmp.PartialEqSlice.eq_homo_spec u256.U256.Insts.CoreCmpPartialEqU256 a.to_slice b.to_slice fun x y => by
    obtain ⟨c, e, h⟩ := spec_imp_exists (wide_same x y)
    have := ne_of_eq u256.U256.Insts.CoreCmpPartialEqU256 e
    show core.cmp.PartialEq.ne.trait_default u256.U256.Insts.CoreCmpPartialEqU256 x y ⦃ _ ⦄
    rw [this, spec_ok, ← h]; simp
  simp only [core.slice.cmp.PartialEqSlice.eq, Slice.length, to_slice_val] at this
  refine spec_mono this fun r h => Iff.trans h ?_
  rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
theorem claim_same (c c' : claim.Claim) : claim.Claim.Insts.CoreCmpPartialEqClaim.eq c c' ⦃ b => b = true ↔ c = c' ⦄ := by
  cases c; cases c'
  unfold claim.Claim.Insts.CoreCmpPartialEqClaim.eq
  step with vec_same as ⟨b, hb⟩
  split
  · exact spec_mono (centres_same _ _) fun r h => by simp [← hb, *]
  · simp [← hb, *]
theorem plain : Plain := by
  refine ⟨by simp [keys.PublicKey.BYTES, params.PUBLIC_KEY_BYTES], ?_, by simp only [ring.field.BACKEND], fun _ k k' => ?_,
    fun e e' => ?_, fun _ => rfl, fun p p' => ?_, fun p => ?_, fun y y' => ?_, fun _ => rfl⟩
  · unfold verify.Proof.MAX_BYTES params.BODY_BYTES params.MAX_CLAIM_BYTES
    obtain ⟨n, e, h⟩ := spec_imp_exists (Usize.add_spec (x := 852#usize) (y := 99#usize) (by scalar_tac))
    rw [e, show n = 951#usize from UScalar.eq_of_val_eq (by simpa using h)]
  · obtain ⟨b, e, h⟩ := spec_imp_exists (vec_same k.bytes k'.bytes)
    replace e : keys.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq k k' = ok b := e
    rw [e, spec_ok]
    refine ⟨by simp [keys.PublicKey.Insts.CoreCmpPartialEqPublicKey.ne, e], (spec_ok _).2 ((spec_ok _).2 (h.trans ⟨congrArg _, fun e => ?_⟩))⟩
    exact alloc.vec.Vec.ext _ _ (by simpa using congrArg (·.val) e)
  · cases e <;> cases e' <;> simp [error.Error.Insts.CoreCmpPartialEqError.eq, read_discriminant, error.Error.read_discriminant]
  · cases p; cases p'
    unfold verify.Proof.Insts.CoreCmpPartialEqProof.eq
    rw [array_eq, bind_tc_ok]
    split
    · exact spec_mono (claim_same _ _) fun r h => by simp_all
    · simp_all
  · obtain ⟨a, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec u256.U256.Insts.CoreCloneClone p.claim.centres fun _ _ => rfl)
    simp [verify.Proof.Insts.CoreCloneClone.clone, claim.Claim.Insts.CoreCloneClone.clone, array_clone, vec_clone, e]
  · simp [function.Output.Insts.CoreCmpPartialEqOutput.eq, array_eq]
end VrfRefine.LatticeVrf
