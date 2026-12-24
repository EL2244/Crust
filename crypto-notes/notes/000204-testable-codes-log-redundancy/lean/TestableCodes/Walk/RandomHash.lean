import Shared.Probability.Concentration.Jensen
import TestableCodes.Walk.Noise
import TestableCodes.Walk.Restriction

/-!
# Averaging over the hash (Theorem 8.1, Steps 2 and 3)

A few errors usually land in different buckets. So a syndrome of low degree rarely has all its buckets even, and two
such syndromes rarely share more odd buckets than errors. The first fact keeps the mean of a random restriction in
place, and the second keeps its influences small.
-/

namespace TestableCodes.Walk
open Finset Module

/-- Unless a hash has a collision among their errors, two syndromes share no more odd buckets than errors. -/
theorem card_common_buckets_le {ι Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
    {V : LinearCode F₂ ι} {φ : ι → Y} {w w' : Dual F₂ V} (apart : Set.InjOn φ (errorSet w ∪ errorSet w' : Finset ι)) :
    #(oddSet φ w ∩ oddSet φ w') ≤ #(errorSet w ∩ errorSet w') := by
  have source {w : Dual F₂ V} {y : Y} (odd : y ∈ oddSet φ w) : ∃ z ∈ errorSet w, φ z = y := by
    simpa only [errorSet, Cube.mem_ones, F₂.ne_zero_iff] using
      exists_of_push_ne_zero (F₂.ne_zero_iff.2 (Cube.mem_ones.1 odd))
  refine card_le_card_of_surjOn φ fun y common => ?_
  obtain ⟨z, hz, lands⟩ := source (mem_inter.1 common).1
  obtain ⟨z', hz', lands'⟩ := source (mem_inter.1 common).2
  obtain rfl := apart (mem_union_left _ hz) (mem_union_right _ hz') (lands.trans lands'.symm)
  exact ⟨z, mem_inter.2 ⟨hz, hz'⟩, lands⟩

variable {K n d : ℕ} {γ ρ τ : ℝ} {V : LinearCode F₂ (Position n)} {Φ : Law (Hash K n)} {B : V → ℝ}
  (h : CountsErrors V Φ d γ)
include h

/-! ## Step 2 -/

/-- By Jensen's inequality, **a random restriction is at least as stable** as `B` on average. -/
theorem stability_le_ex (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (B : V → ℝ) :
    stability (noise V Φ ρ) B ≤ Φ.ex fun φ => ∑ w, coeff B w ^ 2 * ρ ^ #(oddSet φ.mulVec w) := by
  simp only [stability_eq, eigenvalue_noise h hρ₀ hρ₁, Law.ex_sum, Law.ex_const_mul]
  gcongr with w
  simpa [meanOddBuckets, oddBuckets_eq, oddSet, Cube.card_ones] using
    Φ.jensen_const_rpow hρ₀ fun φ => oddBuckets φ (errors w)

/-- **A random hash hides little Fourier weight** of low degree. -/
theorem ex_hiddenWeight_le (hγ : 0 ≤ γ) (bounded : ∀ f, B f ∈ Set.Icc 0 1) :
    (Φ.ex fun φ => hiddenWeight φ.mulVec B) ≤ highWeight d B + γ := by
  have rare (w : Dual F₂ V) (low : ¬d < degree w) : (Φ.pr fun φ => w ≠ 0 ∧ oddSet φ.mulVec w = ∅) ≤ γ := by
    obtain rfl | nonzero := eq_or_ne w 0
    · simpa using hγ
    · simpa [nonzero, oddSet, Cube.ones_eq_empty] using
        h.pr_push_eq_zero_le (errors_ne_zero nonzero) (by omega : degree w ≤ 100 * d)
  calc (Φ.ex fun φ => hiddenWeight φ.mulVec B)
    _ = ∑ w, coeff B w ^ 2 * Φ.pr fun φ => w ≠ 0 ∧ oddSet φ.mulVec w = ∅ := ex_fourierWeight B Φ _
    _ ≤ highWeight d B + (∑ w, coeff B w ^ 2) * γ := sum_coeff_sq_mul_le B _ hγ (fun _ => Φ.pr_le_one _) rare
    _ ≤ highWeight d B + γ := add_le_add le_rfl (mul_le_of_le_one_left hγ (sum_coeff_sq_le_one bounded))

/-! ## Step 3 -/

theorem ex_common_buckets_le {w w' : Dual F₂ V} (low : degree w ≤ d) (low' : degree w' ≤ d) :
    (Φ.ex fun φ => #(oddSet φ.mulVec w ∩ oddSet φ.mulVec w')) ≤ #(errorSet w ∩ errorSet w') + γ * d := by
  classical
  let Apart (φ : Hash K n) := Set.InjOn φ.mulVec (errorSet w ∪ errorSet w' : Finset _)
  have usually : 1 - γ ≤ Φ.pr Apart :=
    h.separates _ ((card_union_le _ _).trans (by simp only [card_errorSet]; omega))
  have always (φ : Hash K n) : #(oddSet φ.mulVec w ∩ oddSet φ.mulVec w') ≤ d :=
    (card_le_card inter_subset_left).trans ((Cube.card_ones _).trans_le ((hammingNorm_push_le _ _).trans low))
  calc _ ≤ Φ.ex fun φ => #(errorSet w ∩ errorSet w') + if Apart φ then 0 else (d : ℝ) := by
        refine Φ.ex_mono fun φ => ?_
        split_ifs with apart
        · exact_mod_cast card_common_buckets_le apart
        · exact_mod_cast le_add_left (always φ)
    _ = #(errorSet w ∩ errorSet w') + (1 - Φ.pr Apart) * d := by
      rw [Law.ex_add, Law.ex_const, Law.ex_ite, mul_zero, zero_add]
    _ ≤ #(errorSet w ∩ errorSet w') + γ * d := by gcongr; linarith

/-- **If the positions have small influences, then so do the buckets** of a random hash. -/
theorem ex_sum_influence_sq_le (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ) (bounded : ∀ f, B f ∈ Set.Icc 0 1)
    (small : ∀ z, lowInfluence d B z ≤ τ) :
    (Φ.ex fun φ => ∑ y, influence (oddSet φ.mulVec) d B y ^ 2) ≤ d * (τ + γ) := by
  have distance : (2 * d : ℕ) < V.dual.minDist := h.lt_minDist hγ₁ (by omega)
  calc _ ≤ ∑ w with degree w ≤ d, ∑ w' with degree w' ≤ d,
          coeff B w ^ 2 * coeff B w' ^ 2 * (#(errorSet w ∩ errorSet w') + γ * d) := by
        simp only [sum_influence_sq, Law.ex_sum, Law.ex_const_mul]
        gcongr with w hw w' hw'
        exact ex_common_buckets_le h (mem_filter.1 hw).2 (mem_filter.1 hw').2
    _ = ∑ z, lowInfluence d B z ^ 2 + lowWeight d B ^ 2 * (γ * d) := by
      rw [sq (lowWeight d B), lowWeight, fourierWeight_eq, sum_mul_sum]
      simp only [lowInfluence_eq distance, sum_influence_sq, mul_add, sum_add_distrib, sum_mul]
    _ ≤ ∑ z, lowInfluence d B z * τ + 1 * (γ * d) := by
      gcongr with z
      · exact (sq _).trans_le (mul_le_mul_of_nonneg_left (small z) (sum_nonneg fun _ _ => sq_nonneg _))
      · exact pow_le_one₀ (fourierWeight_nonneg _ _) (lowWeight_le_one bounded)
    _ ≤ d * τ + 1 * (γ * d) := by grw [← sum_mul, sum_lowInfluence_le distance bounded]
    _ = d * (τ + γ) := by ring

end TestableCodes.Walk
