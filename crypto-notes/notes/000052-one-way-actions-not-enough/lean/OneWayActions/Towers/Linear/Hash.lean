import OneWayActions.Towers.Basic
import Shared.Probability.RandomLinear

/-!
# Linear hashes

The hash of a vector consists of a few random linear combinations of its coordinates. Shorter hashes are computed from a long
one by taking random linear combinations of its output, and these are the sample (Figure 2).
-/

noncomputable section
namespace OneWayActions
open Matrix
open Fintype (card)

variable (F ι : Type) [Field F] [Fintype F] [Fintype ι]

/-- The hash of a vector is its product with a uniform matrix of `ρ` rows. Over `𝔽₂`, that is `ρ` random parities. -/
@[reducible] def linearHash (ρ : ℕ) : RandomHash (ι → F) :=
  ⟨Matrix (Fin ρ) ι F, Fin ρ → F, unif (Matrix (Fin ρ) ι F), fun W z => W *ᵥ z⟩

variable {F ι}

/-- The hash of a nonzero vector is uniform. -/
theorem pr_mulVec_eq {ρ : ℕ} {z : ι → F} (ne : z ≠ 0) (y : Fin ρ → F) :
    ((unif (Matrix (Fin ρ) ι F)).pr fun W => W *ᵥ z = y) = 1 / card F ^ ρ := by
  simpa using pr_eq_of_unif (law_mulVec (m := Fin ρ) ne) y

theorem separates_linearHash (ρ : ℕ) : (linearHash F ι ρ).Separates (1 / card F ^ ρ) := by
  intro z z' ne
  simpa only [mulVec_sub, sub_eq_zero] using (pr_mulVec_eq (ρ := ρ) (sub_ne_zero.2 ne) 0).le

/-- The sample: `ρ` random combinations of the rows of `W`. -/
def combineRows (ρ : ℕ) {m : ℕ} (W : Matrix (Fin m) ι F) : Law (Matrix (Fin ρ) ι F) :=
  law fun R : Matrix (Fin ρ) (Fin m) F => R * W

theorem refines_combineRows (ρ m : ℕ) : (linearHash F ι ρ).Refines (linearHash F ι m) (combineRows ρ) := by
  intro W _ mem z z' same
  obtain ⟨R, rfl⟩ := mem_support_law.1 mem
  simpa only [mulVec_mulVec] using congrArg (R *ᵥ ·) same

end OneWayActions
