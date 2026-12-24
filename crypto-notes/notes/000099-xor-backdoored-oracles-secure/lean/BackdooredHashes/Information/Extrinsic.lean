import BackdooredHashes.Information.Erasures
import BackdooredHashes.Information.Survivors
import Shared.Probability.Divergence.Information
import Shared.Probability.Part

/-!
# Extrinsic information

Definition 5.1 and Lemma 5.2. The extrinsic information `βⱼ` says how well bit `j` can be predicted from the other free
bits after random erasures. The two facts that drive the proof are here: `βⱼ` is a martingale when other positions are
fixed through the same erasures (`extrinsic_martingale`), and the sum of all `βⱼ` is bounded by the entropy deficiency
(`area_theorem`).

The paper's projection `x_U` of a table onto a set of positions is Mathlib's `U.restrict x`.
-/

noncomputable section
namespace BackdooredHashes
open Finset

variable {I : Type} {η : ℝ}

/-- The entropy deficiency `d(X, U) = |U| - H(x_U)`. -/
def deficiency (X : Source I) (U : Finset I) : ℝ := U.card - (X.map U.restrict).entropy

/-- What the bits in `A` give away about bit `j`, namely `1 - H(xⱼ | x_A)`. -/
def leak (X : Source I) (A : Finset I) (j : I) : ℝ := 1 - X.condEntropy (· j) A.restrict

/-- The extrinsic information `βⱼ(X, U) = 1 - H(xⱼ | x̂_{U - j})`. -/
def extrinsic [Fintype I] [DecidableEq I] (η : ℝ) (X : Source I) (U : Finset I) (j : I) : ℝ :=
  1 - (survivors η (U.erase j)).ex fun A => X.condEntropy (· j) A.restrict

variable (X : Source I) {U U' A B : Finset I} {i j : I}

/-! ## Without erasures -/

theorem projection_eq_iff {x y : I → Bit} : A.restrict x = A.restrict y ↔ ∀ i ∈ A, x i = y i :=
  funext_iff.trans Subtype.forall

theorem entropy_bit_le_one (μ : Law Bit) : μ.entropy ≤ 1 := by
  simpa using μ.entropy_le_of_card_le (k := 1) (by simp)

theorem leak_nonneg (A : Finset I) (j : I) : 0 ≤ leak X A j :=
  sub_nonneg.2 ((X.condEntropy_le_entropy _ _).trans (entropy_bit_le_one _))

theorem leak_mono (h : A ⊆ B) (j : I) : leak X A j ≤ leak X B j :=
  sub_le_sub_left (X.condEntropy_mono _ _ _ _ fun _ _ _ _ same =>
    ⟨projection_eq_iff.2 fun i hi => projection_eq_iff.1 same i (h hi), id⟩) 1

theorem mutualInfo_le_leak (A : Finset I) (j : I) : X.mutualInfo A.restrict (· j) ≤ leak X A j := by
  rw [Law.mutualInfo_comm]
  exact sub_le_sub_right (entropy_bit_le_one _) _

/-- A biased bit can be predicted without looking at the others. This is Pinsker's inequality. -/
theorem bias_sq_le_leak (A : Finset I) (j : I) : bias X j ^ 2 ≤ 2 * leak X A j := by
  have pinsker := sq_ex_sub_le_two_mul_klDiv (X.map (· j)).support_subset_support_unif (φ := bitSign)
    fun u => (abs_bitSign u).le
  have nats : klDiv (X.map (· j)) (unif Bit) ≤ 1 - (X.map (· j)).entropy := by
    simpa [klDiv_unif] using
      mul_le_of_le_one_left (sub_nonneg.2 (entropy_bit_le_one (X.map (· j)))) Real.log_two_lt_one.le
  rw [ex_unif_bitSign, sub_zero, Law.ex_map] at pinsker
  rw [bias, leak]
  linarith [X.condEntropy_le_entropy (· j) A.restrict]

/-- Revealing `f(x)` raises the deficiency, on average, by the information that `f(x)` has about `x_U`. -/
theorem ex_deficiency_cond (f : (I → Bit) → Bit) (U : Finset I) :
    (X.ex fun x => deficiency (X.cond (f · = f x)) U) = deficiency X U + X.mutualInfo U.restrict f := by
  simp only [deficiency, Law.ex_sub, Law.ex_const, Law.mutualInfo, Law.condEntropy_eq_ex, Law.ex_map]
  ring

/-- **Lemma 5.2(e).** A one-bit answer raises the deficiency by at most one on average. -/
theorem deficiency_answer (f : (I → Bit) → Bit) (U : Finset I) :
    (X.ex fun x => deficiency (X.cond (f · = f x)) U) ≤ deficiency X U + 1 := by
  rw [ex_deficiency_cond]
  exact add_le_add le_rfl ((X.mutualInfo_le_entropy_right _ f).trans (entropy_bit_le_one _))

variable [DecidableEq I]

theorem deficiency_nonneg (U : Finset I) : 0 ≤ deficiency X U :=
  sub_nonneg.2 (Law.entropy_le_of_card_le _ (by simp))

/-- The chain rule. A bit accounts for as much of the deficiency as the others give away about it. -/
theorem deficiency_insert (hi : i ∉ A) : deficiency X (insert i A) = deficiency X A + leak X A i := by
  have split := X.entropy_map_congr (insert i A).restrict (fun x => (x i, A.restrict x))
    fun x _ y _ => by simp only [Prod.mk.injEq, projection_eq_iff, forall_mem_insert]
  simp only [deficiency, leak, Law.condEntropy, split, card_insert_of_notMem hi]
  push_cast
  ring

variable [Fintype I]

theorem deficiency_unif (U : Finset I) : deficiency (unif (I → Bit)) U = 0 := by
  rw [deficiency, restrict_def, unif_map, law_restrict Subtype.val_injective, Law.entropy_unif]
  simp [Real.logb_pow]

/-! ## With erasures -/

theorem extrinsic_eq (η : ℝ) (U : Finset I) (j : I) :
    extrinsic η X U j = (survivors η (U.erase j)).ex fun A => leak X A j := by
  simp only [extrinsic, leak, Law.ex_sub, Law.ex_const]

theorem extrinsic_nonneg (η : ℝ) (U : Finset I) (j : I) : 0 ≤ extrinsic η X U j := by
  rw [extrinsic_eq]
  exact Law.ex_nonneg _ _ fun A => leak_nonneg X A j

positivity_lemma deficiency_nonneg extrinsic_nonneg

/-- Erasures do not help in predicting. -/
theorem extrinsic_le_leak (η : ℝ) (U : Finset I) (j : I) : extrinsic η X U j ≤ leak X (U.erase j) j := by
  rw [extrinsic_eq]
  exact Law.ex_le_const_support _ fun A hA => leak_mono X (subset_of_mem_survivors hA) j

theorem extrinsic_unif (η : ℝ) (U : Finset I) (j : I) : extrinsic η (unif (I → Bit)) U j = 0 := by
  have chain := deficiency_insert (unif (I → Bit)) (notMem_erase j U)
  rw [deficiency_unif, deficiency_unif, zero_add] at chain
  exact le_antisymm ((extrinsic_le_leak _ η U j).trans chain.ge) (extrinsic_nonneg _ η U j)

/-- **Lemma 5.2(a),** first inequality. -/
theorem bias_sq_le_extrinsic (η : ℝ) (U : Finset I) (j : I) : bias X j ^ 2 ≤ 2 * extrinsic η X U j := by
  rw [extrinsic_eq, ← Law.ex_const_mul]
  exact Law.const_le_ex _ fun A => bias_sq_le_leak X A j

/-- **Lemma 5.2(a),** second inequality. -/
theorem extrinsic_mono (η : ℝ) (h : U' ⊆ U) (j : I) : extrinsic η X U' j ≤ extrinsic η X U j := by
  rw [extrinsic_eq, extrinsic_eq]
  exact ex_survivors_mono η (erase_subset_erase j h) fun _ _ h => leak_mono X h j

/-- **Lemma 5.2(b), the martingale.** Fixing another position through the erasures does not change `βⱼ` on average. -/
theorem extrinsic_martingale (h0 : 0 ≤ η) (h1 : η ≤ 1) (hi : i ∈ U) (ne : j ≠ i) :
    ((symbol η X i).ex fun u => extrinsic η (restrict X i u) (U.erase i) j) = extrinsic η X U j := by
  have kept (A : Finset I) : leak X (insert i A) j = X.ex fun x => leak (restrict X i (some (x i))) A j := by
    rw [leak, X.condEntropy_congr _ _ (· j) (fun x => (A.restrict x, x i))
      (fun x _ y _ => by simp only [Prod.mk.injEq, projection_eq_iff, forall_mem_insert, and_comm])
      fun _ _ _ _ _ => Iff.rfl, Law.condEntropy_given_pair_eq_ex]
    simp only [leak, Law.ex_sub, Law.ex_const, Law.ex_map, restrict]
  rw [ex_symbol X i h0 h1, extrinsic_eq X η U, ex_survivors h0 h1 (mem_erase.2 ⟨ne.symm, hi⟩), erase_right_comm]
  simp only [extrinsic_eq, restrict_none, kept]
  rw [Law.ex_comm]

/-- **Lemma 5.2(b),** for a position that is fixed without a chance of erasure. -/
theorem extrinsic_reveal (h0 : 0 ≤ η) (h1 : η ≤ 1) (hi : i ∈ U) (ne : j ≠ i) :
    (1 - η) * (X.ex fun x => extrinsic η (restrict X i (some (x i))) (U.erase i) j) ≤ extrinsic η X U j := by
  rw [← extrinsic_martingale X h0 h1 hi ne, ex_symbol X i h0 h1]
  exact le_add_of_nonneg_left (by positivity)

/-- **Lemma 5.2(c).** Fixing a position uses up deficiency: revealing its bit adds none on average, and erasing the bit
removes at least `βᵢ`. -/
theorem deficiency_fix (h0 : 0 ≤ η) (h1 : η ≤ 1) (hi : i ∈ U) :
    ((symbol η X i).ex fun u => deficiency (restrict X i u) (U.erase i)) ≤ deficiency X U - η * extrinsic η X U i := by
  have chain := deficiency_insert X (notMem_erase i U)
  rw [insert_erase hi] at chain
  have erased : deficiency X (U.erase i) ≤ deficiency X U - extrinsic η X U i := by
    linarith [extrinsic_le_leak X η U i]
  have revealed : (X.ex fun x => deficiency (restrict X i (some (x i))) (U.erase i)) ≤ deficiency X U :=
    (ex_deficiency_cond X (· i) _).trans_le (by linarith [mutualInfo_le_leak X (U.erase i) i])
  rw [ex_symbol X i h0 h1, restrict_none]
  linarith [mul_le_mul_of_nonneg_left erased h0, mul_le_mul_of_nonneg_left revealed (sub_nonneg.2 h1)]

/-- **Lemma 5.2(d), the area theorem.** Fix the positions one after another. Each uses up `η βⱼ` of the deficiency on
average, and leaves the other `βⱼ` as they were. -/
theorem area_theorem (h0 : 0 ≤ η) (h1 : η ≤ 1) (U : Finset I) : η * ∑ j ∈ U, extrinsic η X U j ≤ deficiency X U := by
  induction U using Finset.induction_on generalizing X with
  | empty => simpa using deficiency_nonneg X ∅
  | insert i U hi ih =>
    have first := deficiency_fix X h0 h1 (mem_insert_self i U)
    have others : ∑ j ∈ U, extrinsic η X (insert i U) j =
        (symbol η X i).ex fun u => ∑ j ∈ U, extrinsic η (restrict X i u) U j := by
      rw [Law.ex_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [← extrinsic_martingale X h0 h1 (mem_insert_self i U) (ne_of_mem_of_not_mem hj hi), erase_insert hi]
    have rest := (symbol η X i).ex_mono fun u => ih (restrict X i u)
    rw [Law.ex_const_mul, ← others] at rest
    rw [erase_insert hi] at first
    rw [sum_insert hi]
    linarith

end BackdooredHashes
