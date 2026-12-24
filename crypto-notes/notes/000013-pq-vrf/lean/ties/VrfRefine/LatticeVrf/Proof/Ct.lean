import VrfRefine.LatticeVrf.Proof.Abs
/-! # Masks and range checks -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
open ct
theorem is_iff {c : Choice} {p : Prop} [Decidable p] : Is c p ↔ c.val = if p then -1 else 0 := by
  by_cases h : p <;> simp [Is, h]
theorem Is.bv {c : Choice} {p : Prop} [Decidable p] (h : Is c p) : c.bv = if p then BitVec.allOnes 64 else 0 :=
  Scalar.bv_of_sign (is_iff.1 h)
theorem Is.of_bv {c : Choice} {p : Prop} [Decidable p] (h : c.bv = if p then BitVec.allOnes 64 else 0) : Is c p := by
  refine is_iff.2 (show c.bv.toInt = _ from ?_)
  rw [h]; split_ifs <;> rfl
@[step] theorem negative_spec (x : I64) : Choice.negative x ⦃ c => Is c (x.val < 0) ⦄ := by
  unfold Choice.negative
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  rw [is_iff, hj, hi]
  exact Scalar.shr_sign x (k := 63) rfl
@[step] theorem odd_spec (x : U64) : Choice.odd x ⦃ c => Is c (x.val % 2 = 1) ⦄ := by
  unfold Choice.odd
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨c, hc⟩
  have : j.val < 0 ↔ x.val % 2 = 1 := by
    rw [hj, UScalar.hcast_val_eq, hi]
    simp only [U64.size, U64.numBits, Nat.shiftLeft_eq, Int.bmod]
    simp
    omega
  simpa only [Is, this] using hc
@[step] theorem select_spec {p : Prop} [Decidable p] (c : Choice) (a b : I64) (h : Is c p) :
    Choice.select c a b ⦃ r => r = if p then a else b ⦄ := by
  simp only [Choice.select, lift, bind_tc_ok, WP.spec_ok]
  refine (IScalar.eq_equiv_bv_eq _ _).2 ?_
  show b.bv ^^^ (c.bv &&& (a.bv ^^^ b.bv)) = _
  rw [h.bv]; by_cases hc : p
  · simp only [hc, if_true, BitVec.allOnes_and]
    rw [BitVec.xor_comm a.bv, ← BitVec.xor_assoc]; simp
  · simp [hc]
@[step] theorem select_u128_spec {p : Prop} [Decidable p] (c : Choice) (a b : U128) (h : Is c p) :
    Choice.select_u128 c a b ⦃ r => r = if p then a else b ⦄ := by
  simp only [Choice.select_u128, lift, bind_tc_ok, WP.spec_ok]
  have hm : Scalar.Mask (IScalar.hcast .U128 (IScalar.cast .I128 c)) p :=
    Scalar.mask_of_sign (by rw [← is_iff.1 h]; simp) _
  rw [← hm.swap_right a b]
  exact Scalar.ueq (congrArg (b.bv ^^^ ·) (BitVec.and_comm ..))
@[step] theorem declassify_spec {p : Prop} (c : Choice) (h : Is c p) : Choice.declassify c ⦃ r => r = true ↔ p ⦄ := by
  simp only [Choice.declassify, WP.spec_ok, bne_iff_ne, ne_eq, IScalar.eq_equiv]
  rcases h with ⟨e, h⟩ | ⟨e, h⟩ <;> simp [e, h]
@[step] theorem not_spec {p : Prop} (c : Choice) (h : Is c p) : Choice.Insts.CoreOpsBitNotChoice.not c ⦃ r => Is r (¬ p) ⦄ := by
  classical
  simp only [Choice.Insts.CoreOpsBitNotChoice.not, lift, bind_tc_ok, WP.spec_ok]
  refine .of_bv (show ~~~c.bv = _ from ?_)
  rw [h.bv]; by_cases hc : p <;> simp [hc]
@[step] theorem and_spec {p p' : Prop} (c c' : Choice) (h : Is c p) (h' : Is c' p') :
    Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand c c' ⦃ r => Is r (p ∧ p') ⦄ := by
  classical
  simp only [Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand, lift, bind_tc_ok, WP.spec_ok]
  refine .of_bv (show c.bv &&& c'.bv = _ from ?_)
  rw [h.bv, h'.bv]; by_cases hc : p <;> by_cases hc' : p' <;> simp [hc, hc']
@[step] theorem or_spec {p p' : Prop} (c c' : Choice) (h : Is c p) (h' : Is c' p') :
    Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor c c' ⦃ r => Is r (p ∨ p') ⦄ := by
  classical
  simp only [Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor, lift, bind_tc_ok, WP.spec_ok]
  refine .of_bv (show c.bv ||| c'.bv = _ from ?_)
  rw [h.bv, h'.bv]; by_cases hc : p <;> by_cases hc' : p' <;> simp [hc, hc']
theorem true_is : Is Choice.TRUE True := by simp [Is, Choice.TRUE]
theorem Is.congr {c : Choice} {p p' : Prop} (h : Is c p) (e : p ↔ p') : Is c p' := by simpa only [Is, ← e] using h
@[step] theorem checks_new_spec : RangeChecks.new ⦃ r => Fine r ⦄ := by simp [RangeChecks.new, Fine]
theorem or_nonneg (x y : I32) : 0 ≤ (x ||| y).val ↔ 0 ≤ x.val ∧ 0 ≤ y.val := by
  show 0 ≤ (x.bv ||| y.bv).toInt ↔ 0 ≤ x.bv.toInt ∧ 0 ≤ y.bv.toInt
  have e (z : BitVec 32) : 0 ≤ z.toInt ↔ z.msb = false := by rw [BitVec.msb_eq_toInt]; simp
  simp only [e, BitVec.msb_or, Bool.or_eq_false_iff]
@[step] theorem within_spec (r : RangeChecks) (v lo hi : I32) (hv : |v.val| < 2 ^ 30) (hl : |lo.val| < 2 ^ 30) (hh : |hi.val| < 2 ^ 30) :
    r.within v lo hi ⦃ r' => Fine r' ↔ Fine r ∧ lo.val ≤ v.val ∧ v.val ≤ hi.val ⦄ := by
  rw [abs_lt] at hv hl hh
  unfold RangeChecks.within
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  simp only [lift, bind_tc_ok, WP.spec_ok, Fine, or_nonneg, hi, hj, sub_nonneg]
@[step] theorem keeps_spec (r : RangeChecks) (v m w : I32) (hv : |v.val| < 2 ^ 29) (hm : |m.val| < 2 ^ 29) (hw : |w.val| < 2 ^ 29) :
    r.keeps_from_ends v m w ⦃ r' => Fine r' ↔ Fine r ∧ Keeps v.val m.val w.val ⦄ := by
  unfold RangeChecks.keeps_from_ends
  rw [abs_lt] at hv hm hw
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  refine WP.spec_mono (within_spec r v m j (by rw [abs_lt]; omega) (by rw [abs_lt]; omega) (by rw [abs_lt]; omega)) fun r' h => ?_
  rw [h, Keeps, hj, hi, Int.le_sub_one_iff]
@[step] theorem passed_spec (r : RangeChecks) : r.passed ⦃ c => Is c (Fine r) ⦄ := by
  unfold RangeChecks.passed
  step as ⟨i, hi⟩
  step as ⟨c, hc⟩
  refine WP.spec_mono (not_spec c hc) fun r' h => h.congr ?_
  simp [hi, Fine]
end VrfRefine.LatticeVrf
