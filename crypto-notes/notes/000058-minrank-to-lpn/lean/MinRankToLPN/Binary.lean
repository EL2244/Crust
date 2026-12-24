import MinRankToLPN.Definitions
import Shared.Probability.Basic
import Shared.Complexity.Math.F2

/-! # Binary LPN is LPN over the field with two elements -/

noncomputable section
namespace MinRankToLPN
open Complexity Cryptography

/-- The field with two elements. -/
abbrev binary : BinaryField := ⟨F2, 1, (LinearEquiv.funUnique (Fin 1) F2 F2).symm⟩

/-- A bit that is replaced is wrong half of the time. -/
theorem fieldLPN_binary (k D : ℕ) {η : ℝ} (pos : 0 ≤ η) (le : η ≤ 1 / 2) : fieldLPN F2 k D (2 * η) = (lpn k D η).sample := by
  have one (y : F2) : ((coin (2 * η)).bind fun replaced => (unif F2).map fun u => if replaced then u else y) =
      (bernoulliBit η).map fun e => y + e := Law.ext' fun φ => by
    simp only [Law.ex_bind, Law.ex_map]
    rw [ex_coin (by linarith) (by linarith), ex_bernoulliBit pos (by linarith), ex_unif_F2, ex_unif_F2]
    rcases F2.eq_zero_or_one y with rfl | rfl <;> simp [show (1 + 1 : F2) = 0 from rfl] <;> ring
  simp only [fieldLPN, NoisyEquations.sample, NoisyEquations.planted, lpn, Law.bind_eq, Law.bind_map]
  refine Law.bind_congr (unif (Fin D → Fin k → F2)) fun A => Law.bind_congr (unif _) fun s => ?_
  have all := congrArg Law.pi (funext fun i => one (A i ⬝ᵥ s))
  simp only [Law.pi_bind, Law.pi_map, ← unif_pi] at all
  exact congrArg (·.map fun y => (A, y)) all

end MinRankToLPN
