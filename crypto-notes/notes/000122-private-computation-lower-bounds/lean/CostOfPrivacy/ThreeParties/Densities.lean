import Shared.Probability.Basic
import Shared.LinearAlgebra.Logb

/-!
# Information densities (Lemma 9.5)

Entropy is the mean of the *surprise* `-log P(v_I)`, and conditional mutual information is the mean of an
*information density*. A density can be negative, but is unlikely to be very negative. Both parts of Lemma 9.5 come
from the one inequality `E[2 ^ (-density)] ≤ 1`.
-/

noncomputable section

namespace CostOfPrivacy.ThreeParties

open Finset Real

variable {Ω ι V : Type} (P : Law Ω) (v : Ω → ι → V)

/-- The probability that the coordinates in `I` have the values that they have in `ω`. -/
def marginal (I : Finset ι) (ω : Ω) : ℝ := P.pr fun ω' => ∀ j ∈ I, v ω' j = v ω j

/-- The surprise of the coordinates in `I`, in bits. -/
def surprise (I : Finset ι) (ω : Ω) : ℝ := -logb 2 (marginal P v I ω)

/-- The information density between the coordinates in `I` and those in `J`, given those in both. -/
def density [DecidableEq ι] (I J : Finset ι) (ω : Ω) : ℝ :=
  surprise P v I ω + surprise P v J ω - surprise P v (I ∪ J) ω - surprise P v (I ∩ J) ω

@[simp] theorem surprise_empty (ω : Ω) : surprise P v ∅ ω = 0 := by simp [surprise, marginal]

variable {P} in
theorem two_rpow_neg_surprise {ω : Ω} (hω : ω ∈ P.support) (I : Finset ι) :
    2 ^ (-surprise P v I ω) = marginal P v I ω := by
  rw [surprise, neg_neg]
  exact two_rpow_logb (Law.pr_pos_iff.2 ⟨ω, hω, fun _ _ => rfl⟩)

/-- An event that fixes the coordinates in `I` is no more likely than their values. -/
private theorem ex_div_marginal_le (I : Finset ι) (E : Ω → Prop) [DecidablePred E]
    (fixes : ∀ a b, E a → E b → ∀ j ∈ I, v a j = v b j) :
    (P.ex fun ω => (if E ω then 1 else 0) / marginal P v I ω) ≤ 1 :=
  calc _ ≤ P.ex fun ω => (if E ω then 1 else 0) / P.pr E := P.ex_mono_support fun ω hω => by
        split_ifs with h
        · exact one_div_le_one_div_of_le (Law.pr_pos_iff.2 ⟨ω, hω, h⟩) (P.pr_mono fun a ha => fixes a ω ha h)
        · simp
    _ ≤ 1 := by rw [Law.ex_div_const, ← Law.pr_eq]; exact div_self_le_one _

variable [DecidableEq ι]

theorem ex_two_rpow_neg_density_le (I J : Finset ι) : (P.ex fun ω => 2 ^ (-density P v I J ω)) ≤ 1 := by
  classical
  -- The execution `ω` is glued from the `I`-part of `a` and the `J`-part of `b`.
  let Glued (a b ω : Ω) : Prop := (∀ j ∈ I, v a j = v ω j) ∧ ∀ j ∈ J, v b j = v ω j
  let Fit (a b : Ω) : Prop := ∀ j ∈ I ∩ J, v a j = v b j
  let weight (a b ω : Ω) : ℝ := (if Glued a b ω then 1 else 0) / marginal P v (I ∪ J) ω
  have expand (ω) (hω : ω ∈ P.support) :
      2 ^ (-density P v I J ω) = P.ex fun a => P.ex fun b => weight a b ω / marginal P v (I ∩ J) ω := by
    have : -density P v I J ω =
        -surprise P v I ω + -surprise P v J ω - -surprise P v (I ∪ J) ω - -surprise P v (I ∩ J) ω := by
      rw [density]; ring
    simp only [this, rpow_sub two_pos, rpow_add two_pos, two_rpow_neg_surprise v hω, weight, Law.ex_div_const]
    rw [marginal, marginal, ← Law.pr_prod_and, Law.pr_prod, P.ex_congr fun a => P.pr_eq (Glued a · ω)]
  have glue (a b) : (P.ex fun ω => weight a b ω / marginal P v (I ∩ J) ω) ≤
      (if Fit a b then 1 else 0) / marginal P v (I ∩ J) b := by
    have factor (ω) : weight a b ω / marginal P v (I ∩ J) ω =
        weight a b ω * ((if Fit a b then 1 else 0) / marginal P v (I ∩ J) b) := by
      by_cases h : Glued a b ω
      · have same : marginal P v (I ∩ J) b = marginal P v (I ∩ J) ω :=
          P.pr_congr fun c => forall₂_congr fun j hj => by rw [h.2 j (mem_inter.1 hj).2]
        have fit : Fit a b := fun j hj => (h.1 j (mem_inter.1 hj).1).trans (h.2 j (mem_inter.1 hj).2).symm
        rw [ite_eq_left fit, same, mul_one_div]
      · simp only [weight, ite_eq_right h, zero_div, zero_mul]
    rw [P.ex_congr factor, Law.ex_mul_const]
    refine mul_le_of_le_one_left (div_nonneg (by positivity) (P.pr_nonneg _)) (ex_div_marginal_le P v _ _ ?_)
    exact fun ω ω' h h' j hj => (mem_union.1 hj).elim (fun m => (h.1 j m).symm.trans (h'.1 j m))
      fun m => (h.2 j m).symm.trans (h'.2 j m)
  rw [P.ex_congr_support expand, Law.ex_comm]
  refine P.ex_le_const fun a => ?_
  rw [Law.ex_comm]
  exact (P.ex_mono (glue a)).trans (ex_div_marginal_le P v _ _ fun b b' h h' j hj => (h j hj).symm.trans (h' j hj))

/-- A density is below `-log c` with probability at most `1 / c`. -/
theorem pr_density_lt_le (I J : Finset ι) {c : ℝ} (hc : 0 < c) :
    (P.pr fun ω => density P v I J ω < -logb 2 c) ≤ 1 / c :=
  calc _ ≤ P.pr fun ω => c ≤ 2 ^ (-density P v I J ω) :=
        P.pr_mono fun ω h => le_rpow_of_logb_le one_lt_two (by linarith)
    _ ≤ (P.ex fun ω => 2 ^ (-density P v I J ω)) / c := P.pr_ge_le (fun ω => by positivity) hc
    _ ≤ 1 / c := div_le_div_of_nonneg_right (ex_two_rpow_neg_density_le P v I J) hc.le

end CostOfPrivacy.ThreeParties
