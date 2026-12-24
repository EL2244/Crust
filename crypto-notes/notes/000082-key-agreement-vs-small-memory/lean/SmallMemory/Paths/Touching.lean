import Mathlib

/-!
# The paths that touch given rows (Section 6.3)

`U B` stands for the sum of the paths that touch no row outside `B`. The sums of the paths that touch exactly the rows in `A`, or at
most `s` rows, are defined from it by inclusion and exclusion, so that single paths never have to be written down.
-/

noncomputable section
namespace SmallMemory
open Finset
variable {ι M : Type} [DecidableEq ι]

section
variable [AddCommGroup M] {U V : Finset ι → M} {A : Finset ι} {ρ : ι}

/-- `U[A]`, the sum of the paths that touch exactly the rows in `A` (6.3). -/
def touching (U : Finset ι → M) (A : Finset ι) : M := ∑ B ∈ A.powerset, (-1 : ℤ) ^ (#A + #B) • U B

/-- `U^{≤s}`, the sum of the paths that touch at most `s` rows. -/
def truncate [Fintype ι] (s : ℕ) (U : Finset ι → M) : M := ∑ A with #A ≤ s, touching U A

omit [DecidableEq ι] in
@[simp] theorem touching_empty : touching U ∅ = U ∅ := by simp [touching]

theorem touching_insert (h : ρ ∉ A) : touching U (insert ρ A) = touching (fun B => U (insert ρ B)) A - touching U A := by
  simp only [touching, sum_powerset_insert h, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun B hB => ?_
  rw [card_insert_of_notMem h, card_insert_of_notMem fun hρ => h (mem_powerset.1 hB hρ)]
  simp [pow_add, sub_eq_neg_add]

omit [DecidableEq ι] in
theorem touching_congr (h : ∀ B ⊆ A, U B = V B) : touching U A = touching V A :=
  sum_congr rfl fun B hB => by rw [h B (mem_powerset.1 hB)]

omit [DecidableEq ι] in
theorem touching_add : touching (fun B => U B + V B) A = touching U A + touching V A := by
  simp only [touching, smul_add, sum_add_distrib]

omit [DecidableEq ι] in
theorem touching_sub : touching (fun B => U B - V B) A = touching U A - touching V A := by
  simp only [touching, smul_sub, sum_sub_distrib]

/-- No path touches a row that makes no difference. -/
theorem touching_eq_zero (hρ : ρ ∈ A) (h : ∀ B, U (insert ρ B) = U B) : touching U A = 0 := by
  rw [← insert_erase hρ, touching_insert (notMem_erase ρ A)]
  simp only [h, sub_self]

/-- Every path touches exactly one set of rows. -/
theorem sum_touching (U : Finset ι → M) (B : Finset ι) : ∑ A ∈ B.powerset, touching U A = U B := by
  induction B using Finset.induction_on generalizing U with
  | empty => simp
  | insert ρ B hρ ih =>
    rw [sum_powerset_insert hρ, ← sum_add_distrib, ← ih fun B => U (insert ρ B)]
    exact sum_congr rfl fun A hA => by rw [touching_insert fun h => hρ (mem_powerset.1 hA h), add_sub_cancel]

/-- `U[A]` has `2 ^ #A` terms, in whichever norm they are measured. -/
theorem touching_le (p : AddGroupSeminorm M) {c : ℝ} (h : ∀ B ⊆ A, p (U B) ≤ c) : p (touching U A) ≤ 2 ^ #A * c := by
  induction A using Finset.induction_on generalizing U with
  | empty => simpa using h ∅ Subset.rfl
  | insert ρ A hρ ih =>
    have h₁ := ih (U := fun B => U (insert ρ B)) fun B hB => h _ (insert_subset_insert ρ hB)
    have h₂ := ih fun B hB => h B (hB.trans (subset_insert ρ A))
    rw [touching_insert hρ, card_insert_of_notMem hρ, pow_succ]
    linarith [map_sub_le_add p (touching (fun B => U (insert ρ B)) A) (touching U A)]

end

/-! ## One more query

A query is a sum, with one term `D ρ` for each row and one term `Q₀` for all other inputs (6.2). -/

variable [Ring M]

/-- After a query, a path touches exactly `A` if it did so before and stays inside `A`, or if it now touches its last row. -/
theorem touching_mul (Q₀ : M) (D : ι → M) (U : Finset ι → M) (A : Finset ι) :
    touching (fun B => (Q₀ + ∑ ρ ∈ B, D ρ) * U B) A =
      (Q₀ + ∑ ρ ∈ A, D ρ) * touching U A + ∑ ρ ∈ A, D ρ * touching U (A.erase ρ) := by
  induction A using Finset.induction_on generalizing Q₀ U with
  | empty => simp
  | insert σ A hσ ih =>
    have shifted : touching (fun B => (Q₀ + ∑ ρ ∈ insert σ B, D ρ) * U (insert σ B)) A =
        touching (fun B => (Q₀ + D σ + ∑ ρ ∈ B, D ρ) * U (insert σ B)) A :=
      touching_congr fun B hB => by rw [sum_insert fun h => hσ (hB h), add_assoc]
    have erased : ∑ ρ ∈ A, D ρ * touching U ((insert σ A).erase ρ) =
        ∑ ρ ∈ A, (D ρ * touching (fun B => U (insert σ B)) (A.erase ρ) - D ρ * touching U (A.erase ρ)) :=
      sum_congr rfl fun ρ hρ => by
        rw [erase_insert_of_ne (by rintro rfl; exact hσ hρ), touching_insert fun h => hσ (mem_of_mem_erase h), mul_sub]
    rw [touching_insert hσ, shifted, ih, ih, sum_insert hσ, sum_insert hσ, erased, sum_sub_distrib, erase_insert hσ,
      touching_insert hσ]
    simp only [add_mul, mul_sub]
    abel

/-- **Grouping the paths.** The paths that a query takes beyond `s` rows are those that reach a set `A` of `s + 1` rows at this
very query: those that now touch `A`, less those that did so before. -/
theorem truncate_mul [Fintype ι] {Q : Finset ι → M} (splits : ∃ (Q₀ : M) (D : ι → M), ∀ B, Q B = Q₀ + ∑ ρ ∈ B, D ρ)
    (U : Finset ι → M) (s : ℕ) :
    Q univ * truncate s U - truncate s (fun B => Q B * U B) =
      ∑ A ∈ powersetCard (s + 1) univ, (touching (fun B => Q B * U B) A - Q A * touching U A) := by
  obtain ⟨Q₀, D, hQ⟩ := splits
  let new (A : Finset ι) : M := ∑ ρ ∈ A, D ρ * touching U (A.erase ρ)
  have step (A) : touching (fun B => Q B * U B) A = Q A * touching U A + new A := by simp only [hQ, touching_mul, new]
  have leave : ∑ A with #A ≤ s, (Q univ - Q A) * touching U A = ∑ A with #A ≤ s + 1, new A := by
    have (A : Finset ι) : Q univ - Q A = ∑ ρ ∈ Aᶜ, D ρ := by rw [hQ, hQ A, ← sum_add_sum_compl A]; abel
    simp only [this, sum_mul, new, sum_sigma']
    refine sum_bij' (fun p _ => ⟨insert p.2 p.1, p.2⟩) (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_ <;>
      rintro ⟨A, ρ⟩ <;> simp +contextual [card_insert_of_notMem, card_erase_of_mem]
  have last : ∑ A with #A ≤ s + 1, new A = ∑ A with #A ≤ s, new A + ∑ A ∈ powersetCard (s + 1) univ, new A := by
    rw [← sum_union (disjoint_left.2 fun A => by simp [mem_powersetCard]; omega)]
    exact sum_congr (ext fun A => by simp [mem_powersetCard]; omega) fun _ _ => rfl
  simp only [sub_mul, sum_sub_distrib, last] at leave
  simp only [truncate, step, add_sub_cancel_left, mul_sum, sum_add_distrib]
  rw [← sub_sub, leave, add_sub_cancel_left]

end SmallMemory
