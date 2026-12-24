import OneInstance.Gates.Residues
import Shared.Cryptography.Noise.Circuits

/-!
# Vectors and systems modulo 8191
-/

noncomputable section
namespace OneInstance
open Complexity Cryptography Cryptography.Noise Matrix
open Fintype (card)

variable {α ι rows columns : Type} [Bits α] [Fintype ι] [Fintype rows] [Fintype columns] {s : ℕ}

/-- An inner product takes one multiplication and one addition for each entry, which is fewer than `2¹¹` gates. -/
theorem hasCirc_add_dotProduct : HasCirc (fun p : Zq × (ι → Zq) × (ι → Zq) => p.1 + p.2.1 ⬝ᵥ p.2.2) (card ι * 2 ^ 11) :=
  hasCirc_add_sum Finset.univ (f := fun i (p : Zq × (ι → Zq) × (ι → Zq)) => p.2.1 i * p.2.2 i) IsProj.id.fst fun i =>
    (hasCirc_add_mul IsProj.id.snd (by fun_prop) (by fun_prop)).mono (by norm_num)

/-- A system is computed entry by entry. -/
theorem hasCirc_system {f : α → System Zq rows columns} (matrix : ∀ i j, HasCirc (fun x => (f x).1 i j) s)
    (vector : ∀ i, HasCirc (fun x => (f x).2 i) s) : HasCirc f (card rows * (card columns + 1) * s) :=
  ((hasCirc_matrix matrix).prodMk (HasCirc.pi_const vector)).mono (le_of_eq (by ring))

end OneInstance
