import Shared.Probability.Basic

/-! # Hybrid arguments over a finite type -/

noncomputable section
namespace SymmetricActions.Cards
open Finset

variable {ι : Type} [Fintype ι]

/-- The elements that come before `i` in a fixed order. -/
def earlier (i : ι) : Finset ι := {j | (Fintype.equivFin ι j).1 < Fintype.equivFin ι i}

@[simp] theorem notMem_earlier (i : ι) : i ∉ earlier i := by simp [earlier]

/-- The elements are switched one at a time. -/
theorem hybrid [DecidableEq ι] (f : Finset ι → ℝ) {δ : ℝ} (h : ∀ i, |f (insert i (earlier i)) - f (earlier i)| ≤ δ) :
    |f Finset.univ - f ∅| ≤ Fintype.card ι * δ := by
  suffices ∀ k ≤ Fintype.card ι, |f {j | (Fintype.equivFin ι j).1 < k} - f ∅| ≤ k * δ by simpa using this _ le_rfl
  intro k le
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨i, rfl⟩ : ∃ i, (Fintype.equivFin ι i).1 = k := ⟨(Fintype.equivFin ι).symm ⟨k, le⟩, by simp⟩
    have next : ({j | (Fintype.equivFin ι j).1 < (Fintype.equivFin ι i).1 + 1} : Finset ι) = insert i (earlier i) := by
      ext j
      simp only [earlier, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        ← (Fintype.equivFin ι).injective.eq_iff, Fin.ext_iff]
      omega
    rw [next, Nat.cast_succ, add_one_mul, add_comm]
    exact (abs_sub_le ..).trans (add_le_add (h i) (ih (by omega)))

end SymmetricActions.Cards
