import VrfRefine.AsconRing.Proof.Bits
/-! # The field -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el)
open Common (Bytes)
open primitives.field
theorem el_word (x : U128) : (el x).word = x.val := rfl
theorem el_inj : Function.Injective el := fun x y h => (UScalar.eq_equiv ..).2 (by rw [← el_word, h, el_word])
theorem el_eq (x : U128) : el x = Gf.ofWord x.val := (Gf.ofWord_word (el x)).symm
@[simp] theorem el_ZERO : el Gf128.ZERO = 0 := by unfold Gf128.ZERO; rfl
@[simp] theorem el_ONE : el Gf128.ONE = 1 := by unfold Gf128.ONE; rfl
@[step] theorem add_spec (a b) : Gf128.Insts.CoreOpsArithAddGf128Gf128.add a b ⦃ c => el c = el a + el b ⦄ := by
  unfold Gf128.Insts.CoreOpsArithAddGf128Gf128.add
  simp only [lift, bind_tc_ok, spec_ok]; rfl
@[step] theorem add_assign_spec (a b) : Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign a b ⦃ c => el c = el a + el b ⦄ := by
  unfold Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign
  simp only [lift, bind_tc_ok, spec_ok]; rfl
theorem portable_mul (a b) : backend.portable.mul a b ⦃ c => el c = el a * el b ⦄ := by
  unfold backend.portable.mul
  step as ⟨c, hc⟩
  exact hc
@[step] theorem mul_spec (a b) : Gf128.Insts.CoreOpsArithMulGf128Gf128.mul a b ⦃ c => el c = el a * el b ⦄ := portable_mul a b
@[step] theorem dot_spec (a b : Slice Gf128) (h : a.val.length = b.val.length) :
    backend.dot a b ⦃ c => el c = ∑ i ∈ range a.val.length, el a.val[i]! * el b.val[i]! ⦄ := by
  have l : ∀ u, Primitives.Sums u 0 → backend.portable.dot_loop ⟨0#usize, a.len⟩ a b u
      ⦃ v => Primitives.Sums v (∑ i ∈ range a.val.length, el a.val[i]! * el b.val[i]!) ⦄ := fun u hu => by
    unfold backend.portable.dot_loop
    refine index_loop _ (fun k v => Primitives.Sums v (∑ i ∈ range k, el a.val[i]! * el b.val[i]!)) _ _ _ _ (by simp) hu ?_ ?_
    · intro i it it' x hi e hx
      simp only [backend.portable.dot_loop.body, e, bind_tc_ok]
      rw [Slice.len_val] at hi
      step as ⟨f, hf⟩
      step as ⟨g, hg⟩
      step with Primitives.add_product_spec x f g hx as ⟨v, hv⟩
      refine ⟨_, rfl, ?_⟩
      rwa [sum_range_succ, getElem!_pos a.val _ hi, getElem!_pos b.val _ (h ▸ hi), ← hf, ← hg]
    · intro it it' x e hx
      simp only [backend.portable.dot_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using hx⟩
  unfold backend.dot backend.portable.dot
  step
  step as ⟨u, hu⟩
  step with l u hu as ⟨v, hv⟩
  step with Primitives.reduce_spec v hv as ⟨c, hc⟩
  exact hc
@[step] theorem mul_each_spec {N : Usize} (a b : Array Gf128 N) :
    backend.mul_each a b ⦃ c => ∀ i < N.val, el c.val[i]! = el a.val[i]! * el b.val[i]! ⦄ := by
  unfold backend.mul_each backend.portable.mul_each backend.portable.mul_each_loop
  refine spec_mono (fill_loop _ (fun j x => el x = el a.val[j]! * el b.val[j]!) _ _ _ (by simp) le_rfl ?_ ?_) ?_
  · intro i it it' x _ hi e _ hx
    simp only [backend.portable.mul_each_loop.body, e, bind_tc_ok]
    step as ⟨f, hf⟩
    step as ⟨g, hg⟩
    step with portable_mul as ⟨y, hy⟩
    step as ⟨z, hz⟩
    exact ⟨y, by rw [hy, hf, hg, ← getElem!_pos, ← getElem!_pos, hx _ (.inr le_rfl)], by rw [hz]⟩
  · intro it it' w e
    simp only [backend.portable.mul_each_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · exact fun r hr i hi => hr.1 i (by simp) hi
@[step] theorem from_bit_spec (b : U64) (h : b.val ≤ 1) : Gf128.from_bit b ⦃ c => el c = algebraMap (ZMod 2) _ (bit b.val 0) ⦄ := by
  unfold Gf128.from_bit
  simp only [lift, bind_tc_ok, spec_ok]
  refine Gf.word_injective ?_
  rw [el_word, U64.cast_U128_val_eq]
  generalize b.val = n at *
  interval_cases n <;> simp [bit] <;> rfl
@[step] theorem times_bit_spec (x) (b : U64) (h : b.val ≤ 1) : Gf128.times_bit x b ⦃ c => el c = bit b.val 0 • el x ⦄ := by
  unfold Gf128.times_bit
  simp only [lift, bind_tc_ok]
  step as ⟨m, hm⟩
  step as ⟨s, hs, _⟩
  have : Mask (s ||| UScalar.cast .U128 m) (b.val = 1) := .of_val <| by
    rw [UScalar.val_or, hs, U64.cast_U128_val_eq, hm.val, U128.size_eq]
    split <;> decide +kernel
  refine Gf.word_injective ?_
  rw [el_word, this.and_right]
  generalize b.val = n at *
  interval_cases n <;> simp [bit] <;> rfl
@[step] theorem subset_sum_spec (t : Slice U128) (b : U128) (h : t.val.length ≤ 128) :
    Gf128.subset_sum t b ⦃ c => el c = ∑ i ∈ range t.val.length, bit b.val i • el t.val[i]! ⦄ := by
  unfold Gf128.subset_sum Gf128.subset_sum_loop
  refine index_loop _ (fun k v => el v = ∑ i ∈ range k, bit b.val i • el t.val[i]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    simp only [Gf128.subset_sum_loop.body, e, bind_tc_ok, lift]
    rw [Slice.len_val] at hi
    step as ⟨f, hf⟩
    step as ⟨s, hs, _⟩
    have e : (UScalar.cast .U64 s &&& 1#u64).val = (b.val.testBit i.val).toNat := by
      rw [and_low (k := 1) rfl, UScalar.cast_val_eq, hs, ← shift_mod_two]; simp
    step with times_bit_spec f _ (e ▸ Bool.toNat_le _) as ⟨g, hg⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [sum_range_succ, hy, hx, hg, e, hf, ← getElem!_pos]
    congr 2; unfold bit; cases b.val.testBit i.val <;> rfl
  · intro it it' x e hx
    simp only [Gf128.subset_sum_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hx⟩
@[step] theorem invert_spec (x) : Gf128.invert x ⦃ c => el c = (el x)⁻¹ ⦄ := by
  unfold Gf128.invert Gf128.invert_loop
  refine index_loop _ (fun k (v : Gf128 × Gf128) => 1 ≤ k ∧ el v.1 = el x ^ 2 ^ (k - 1) ∧ el v.2 = el x ^ (2 ^ k - 2)) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨s, p⟩ hi e ⟨h1, hs, hp⟩
    simp only [Gf128.invert_loop.body, e, bind_tc_ok]
    step as ⟨s', hs'⟩
    step as ⟨p', hp'⟩
    obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
    have := Nat.one_le_two_pow (n := k)
    have e : el s' = el x ^ 2 ^ (k + 1) := by rw [hs', hs, hk, ← pow_add, pow_succ, Nat.mul_two]; rfl
    refine ⟨_, rfl, by omega, by rw [hk]; exact e, ?_⟩
    rw [hp', hp, e, hk, ← pow_add]; congr 1; simp only [pow_succ]; omega
  · rintro it it' ⟨s, p⟩ e ⟨-, -, hp⟩
    simp only [Gf128.invert_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hp.trans ?_⟩
    by_cases z : el x = 0
    · rw [z, inv_zero]; exact zero_pow (by decide +kernel)
    · refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_succ, ← FiniteField.pow_card_sub_one_eq_one _ z, Gf.card]; congr 1
end VrfRefine.AsconRing
