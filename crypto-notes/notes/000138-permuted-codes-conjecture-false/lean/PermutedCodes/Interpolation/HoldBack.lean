import Shared.Probability.Basic
import Shared.Probability.Part

/-!
# Holding columns back

Why every test rejects uniform input. The test computes a sparse set `Z` from some columns, and asks whether any guess turns
the other columns into a point of `Z`. Each guess gives a uniform point that is independent of `Z`.
-/

noncomputable section

namespace PermutedCodes

open Finset Function

variable {ι κ B X γ : Type} [Finite ι] [Finite κ] [Finite B] [Nonempty B] [Finite X] [Nonempty X] {z : ℝ}

/-- The fraction of all points that lie in `Z`. -/
def density (Z : Set X) : ℝ := (unif X).pr (· ∈ Z)

/-- The columns `I` are held back. -/
theorem pr_heldBack_le {I : κ → ι} (hI : Injective I) (Z : (ι → B) → Set X)
    (blind : ∀ y y', (∀ i, i ∉ Set.range I → y i = y' i) → Z y = Z y') (sparse : ∀ y, density (Z y) ≤ z)
    (guesses : Finset γ) (undo : γ → (κ → B) → X) (bij : ∀ g ∈ guesses, Bijective (undo g)) :
    (unif (ι → B)).pr (fun y => ∃ g ∈ guesses, undo g (fun u => y (I u)) ∈ Z y) ≤ #guesses * z := by
  classical
  refine Law.pr_exists_mem_le_card_mul _ _ fun g hg => ?_
  -- Draw the columns that are held back a second time.
  rw [unif_fun, Law.iid, ← Law.pi_resample _ (· ∈ Set.range I), Law.pr_bind, ← unif_pi]
  refine Law.ex_le_const _ fun y => le_of_eq_of_le ?_ (sparse y)
  rw [Law.pr_map, density, ← pr_unif_comp (law_bijective (bij g hg)), ← pr_unif_comp (law_restrict hI)]
  refine Law.pr_congr _ fun y' => ?_
  rw [blind _ y fun i hi => ite_eq_right hi]
  simp

/-- One column `i` is held back. -/
theorem pr_heldBack_one_le (i : ι) (Z : (ι → B) → Set X)
    (blind : ∀ y y', (∀ i' ≠ i, y i' = y' i') → Z y = Z y') (sparse : ∀ y, density (Z y) ≤ z)
    (guesses : Finset γ) (undo : γ → B → X) (bij : ∀ g ∈ guesses, Bijective (undo g)) :
    (unif (ι → B)).pr (fun y => ∃ g ∈ guesses, undo g (y i) ∈ Z y) ≤ #guesses * z :=
  pr_heldBack_le (I := fun _ : Unit => i) (fun _ _ _ => rfl) Z
    (fun y y' h => blind y y' fun i' ne => h i' fun ⟨_, eq⟩ => ne eq.symm) sparse guesses (fun g y => undo g (y ()))
    fun g hg => (bij g hg).comp ⟨fun _ _ h => funext fun _ => h, fun b => ⟨fun _ => b, rfl⟩⟩

end PermutedCodes
