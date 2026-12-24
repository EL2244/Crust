import SparseSearchToDecision.Background.Subsets
import SparseSearchToDecision.Estimator.Assignments
import SparseSearchToDecision.Estimator.PlugIn

/-!
# Partial assignments that contain a cover carry little weight (Lemma 5.6)

A function that vanishes on small covers can have components that do not. But at a cover, a component is minus a sum of
components of lower degree, which leave out some samples of the cover. Those samples complete a cover only rarely, so
the weight at covers is charged to the lower components at a low rate.

The key and the target are fixed throughout this file.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Finset Function

variable {ι : Type} [DecidableEq ι] {n k t L : ℕ} {S Γ : Finset ι}

namespace Light

/-- If `g` vanishes on all sets that contain `Γ`, then its alternating sums over the sets `S \ I` with `I ⊆ Γ`
cancel. -/
theorem sum_altSum_sdiff {g : Finset ι → ℝ} (sub : Γ ⊆ S) (zero : ∀ T, Γ ⊆ T → g T = 0) :
    ∑ I ∈ Γ.powerset, EfronStein.altSum (S \ I) g = 0 := by
  induction Γ using Finset.induction_on generalizing S g with
  | empty => simp [EfronStein.altSum, zero]
  | insert j Γ new ih =>
    obtain ⟨j_mem, sub⟩ := insert_subset_iff.1 sub
    rw [sum_powerset_insert new, ← sum_add_distrib,
      ← ih (S := S.erase j) (subset_erase.2 ⟨sub, new⟩) fun T within => zero _ (insert_subset_insert j within)]
    refine sum_congr rfl fun I hI => ?_
    have kept : j ∈ S \ I := mem_sdiff.2 ⟨j_mem, fun mem => new (mem_powerset.1 hI mem)⟩
    have step := EfronStein.altSum_insert (notMem_erase j (S \ I)) g
    rw [insert_erase kept] at step
    rw [step, sdiff_insert, erase_sdiff_comm, sub_add_cancel]

/-- The Cauchy–Schwarz inequality with the weights `(2 L) ^ -#I`, whose sum is at most 1. -/
theorem sq_sum_le (L_pos : 0 < L) (small : #S ≤ L) (r : Finset ι → ℝ) :
    (∑ I ∈ S.powerset.erase ∅, r I) ^ 2 ≤ ∑ I ∈ S.powerset.erase ∅, (2 * L) ^ #I * r I ^ 2 := by
  have pos : (0 : ℝ) < 2 * L := by positivity
  have half : #S * (1 / (2 * L) : ℝ) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ pos]
    linarith [(Nat.cast_le (α := ℝ)).2 small]
  have weights : ∑ I ∈ S.powerset.erase ∅, (1 / (2 * L) : ℝ) ^ #I ≤ 1 :=
    (sum_pow_card_le S (one_div_pos.2 pos).le (by linarith)).trans (by linarith)
  have nonneg (I : Finset ι) : 0 ≤ (2 * L) ^ #I * r I ^ 2 := mul_nonneg (pow_nonneg pos.le _) (sq_nonneg _)
  refine le_trans ?_ (mul_le_of_le_one_left (sum_nonneg fun I _ => nonneg I) weights)
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun I _ => pow_nonneg (one_div_pos.2 pos).le _) (fun I _ => nonneg I)
    fun I _ => ?_
  rw [← mul_assoc, ← mul_pow, one_div_mul_cancel pos.ne', one_pow, one_mul]

variable [Fintype ι] {μ : Law (Sample n k)} {a : Tuple n k} {h : (ι → Sample n k) → ℝ} {z : ι → Sample n k}

/-- At a small cover, the components that leave out some of its samples cancel the component that has them all. -/
theorem sum_component_sdiff (vanishes : ∀ z, ¬GirthAbove t (L + 1) (withTarget a z) → h z = 0) (small : #S ≤ L)
    {Γ : Finset (Option ι)} (within : Γ ⊆ insertNone S) (cover : IsCover t (withTarget a z) Γ) :
    ∑ I ∈ (eraseNone Γ).powerset, component μ h (S \ I) z = 0 := by
  refine sum_altSum_sdiff (fun i hi => some_mem_insertNone.1 (within (mem_eraseNone.1 hi))) fun T sub => ?_
  have still_cover (y : ι → Sample n k) : IsCover t (withTarget a (T.piecewise z y)) Γ := by
    refine (isCover_congr ?_).2 cover
    rintro (_ | i) hi
    · rfl
    · simp [sub (mem_eraseNone.2 hi)]
  have zero (y : ι → Sample n k) : h (T.piecewise z y) = 0 :=
    vanishes _ fun girth => girth.coverFree small Γ within (still_cover y)
  simp only [EfronStein.condEx, zero, Law.ex_const]

/-- So at a cover, a component is bounded by those that leave out covered samples. -/
theorem abs_component_le (vanishes : ∀ z, ¬GirthAbove t (L + 1) (withTarget a z) → h z = 0) (small : #S ≤ L) :
    ind (¬CoverFree t S a z) * |component μ h S z| ≤
      ∑ I ∈ S.powerset.erase ∅, ind (Covered t S I a z) * |component μ h (S \ I) z| := by
  have nonneg (I : Finset ι) : 0 ≤ ind (Covered t S I a z) * |component μ h (S \ I) z| :=
    mul_nonneg (ind_nonneg _) (abs_nonneg _)
  by_cases free : CoverFree t S a z
  · rw [ind_neg (not_not.2 free), zero_mul]
    exact sum_nonneg fun I _ => nonneg I
  obtain ⟨Γ, within, cover⟩ : ∃ Γ ⊆ insertNone S, IsCover t (withTarget a z) Γ := by simpa [CoverFree] using free
  have sub : eraseNone Γ ⊆ S := fun i hi => some_mem_insertNone.1 (within (mem_eraseNone.1 hi))
  calc _ = |∑ I ∈ (eraseNone Γ).powerset.erase ∅, component μ h (S \ I) z| := by
        rw [sum_erase_eq_sub (empty_mem_powerset _), sum_component_sdiff vanishes small within cover, sdiff_empty,
          zero_sub, abs_neg, ind_pos free, one_mul]
    _ ≤ ∑ I ∈ (eraseNone Γ).powerset.erase ∅, ind (Covered t S I a z) * |component μ h (S \ I) z| := by
        refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun I hI => ?_)
        have covered : Covered t S I a z :=
          fun i hi => ⟨Γ, within, mem_eraseNone.1 (mem_powerset.1 (mem_of_mem_erase hI) hi), cover⟩
        rw [ind_pos covered, one_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ (powerset_mono.2 sub)) fun I _ _ => nonneg I

variable [NeZero n] {model : Positions}

/-- The weight of one component at covers, charged to the lower components at the rate `2 L q` for each sample. -/
theorem weight_at_covers_le (tuples : μ.map Prod.fst = model.tuple n k) (large : 2 * k ^ 2 ≤ n) (L_pos : 0 < L)
    (vanishes : ∀ z, ¬GirthAbove t (L + 1) (withTarget a z) → h z = 0) (small : #S ≤ L) :
    ((μ.iid ι).ex fun z => ind (¬CoverFree t S a z) * component μ h S z ^ 2) ≤
      ∑ I ∈ S.powerset.erase ∅, (2 * L * closedBound k t n (2 * k * L)) ^ #I * weight μ h (S \ I) := by
  have pointwise (z : ι → Sample n k) : ind (¬CoverFree t S a z) * component μ h S z ^ 2 ≤
      ∑ I ∈ S.powerset.erase ∅, (2 * L) ^ #I * (ind (Covered t S I a z) * component μ h (S \ I) z ^ 2) := by
    have squared := pow_le_pow_left₀ (mul_nonneg (ind_nonneg _) (abs_nonneg _))
      (abs_component_le (μ := μ) (z := z) vanishes small) 2
    simpa only [mul_pow (ind _), ind_sq, sq_abs] using squared.trans (sq_sum_le L_pos small _)
  refine (Law.ex_mono _ pointwise).trans ?_
  rw [Law.ex_sum]
  refine sum_le_sum fun I hI => ?_
  rw [Law.ex_const_mul, mul_pow (2 * (L : ℝ)), mul_assoc ((2 * (L : ℝ)) ^ #I)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by positivity) _)
  exact ex_covered_mul_le tuples large L_pos small (mem_powerset.1 (mem_of_mem_erase hI)) (fun _ => sq_nonneg _)
    fun z z' same => congrArg (· ^ 2) (EfronStein.component_congr _ h same)

end Light

/-- **Lemma 5.6.** In degrees at most `L`, the partial assignments that contain a cover contribute little to `Φ`. -/
theorem covers_are_light [Fintype ι] [NeZero n] {model : Positions} {μ : Law (Sample n k)} {a : Tuple n k}
    {h : (ι → Sample n k) → ℝ} {β : ℝ} (tuples : μ.map Prod.fst = model.tuple n k) (large : 2 * k ^ 2 ≤ n)
    (L_pos : 0 < L) (rare : Fintype.card ι * L * closedBound k t n (2 * k * L) ≤ 1 / 64)
    (vanishes : ∀ z, ¬GirthAbove t (L + 1) (withTarget a z) → h z = 0) (β_nonneg : 0 ≤ β) (β_le : β ≤ 1) :
    ∑ S : Finset ι with #S ≤ L, β ^ #S * ((μ.iid ι).ex fun z => ind (¬CoverFree t S a z) * component μ h S z ^ 2) ≤
      stability μ h β / 16 := by
  set rate := 2 * L * closedBound k t n (2 * k * L) with rate_eq
  have rate_nonneg : 0 ≤ rate := mul_nonneg (by positivity) (closedBound_nonneg ..)
  have low_rate : Fintype.card ι * rate ≤ 1 / 32 := by rw [rate_eq]; linarith
  have weight_nonneg : ∀ S, 0 ≤ weight μ h S := EfronStein.weight_nonneg _ h
  calc _ ≤ ∑ S : Finset ι with #S ≤ L, β ^ #S * ∑ I ∈ S.powerset.erase ∅, rate ^ #I * weight μ h (S \ I) :=
        sum_le_sum fun S hS => mul_le_mul_of_nonneg_left
          (Light.weight_at_covers_le tuples large L_pos vanishes (mem_filter.1 hS).2) (pow_nonneg β_nonneg _)
    _ ≤ ∑ S : Finset ι, β ^ #S * ∑ I ∈ S.powerset.erase ∅, rate ^ #I * weight μ h (S \ I) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ => mul_nonneg (pow_nonneg β_nonneg _)
          (sum_nonneg fun I _ => mul_nonneg (pow_nonneg rate_nonneg _) (weight_nonneg _))
    _ ≤ 2 * Fintype.card ι * rate * stability μ h β :=
        sum_sum_sdiff_le weight_nonneg β_nonneg β_le rate_nonneg (by linarith)
    _ ≤ 1 / 16 * stability μ h β :=
        mul_le_mul_of_nonneg_right (by linarith)
          (sum_nonneg fun S _ => mul_nonneg (pow_nonneg β_nonneg _) (weight_nonneg S))
    _ = stability μ h β / 16 := by ring

end SparseSearchToDecision
