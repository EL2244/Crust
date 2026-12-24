import Majority.ParityLeaves
import Shared.Probability.Concentration.Chebyshev

/-!
# A jump at the middle survives a random restriction

A restriction fixes about (1 - p) k of the 2k variables to each value, up to a deviation of order √k. So about p k
layers remain on each side of the jump, and the restricted function needs Ω((p k)²) parity leaves.
-/

namespace Majority
open Complexity Finset

variable {ι : Type} [Fintype ι] {f : BoolFn ι} {k : ℕ} {p : ℝ}

private theorem ex_deviation_sq_le (card : Fintype.card ι = 2 * k) (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) :
    ((ℛ ι p).ex fun ρ => (#(fixedTo b ρ) - (1 - p) * k) ^ 2) ≤ 2 * k := by
  let X (_ : ι) (a : Option Bool) : ℝ := if a = some b then 1 else 0
  have count (ρ : Restriction ι) : (#(fixedTo b ρ) : ℝ) = ∑ i, X i (ρ i) := by rw [fixedTo, sum_boole]
  have mean : ((ℛ ι p).ex fun ρ => ∑ i, X i (ρ i)) = (1 - p) * k := by
    refine (Law.ex_pi_sum _ univ X).trans ?_
    cases b <;> simp [X, ex_restrictionCell h0 h1, card] <;> ring
  simp only [count, ← mean]
  refine (Law.variance_pi_sum _ univ X).trans_le
    ((sum_le_sum fun i _ => Law.ex_sub_ex_sq_le _ fun a => ?_).trans (by simp [card]))
  simp only [X]; split_ifs <;> simp

/-- The left half of (3.1). -/
theorem JumpsAt.le_ex_Lxor_restrict [DecidableEq ι] (jump : JumpsAt f k) (card : Fintype.card ι = 2 * k)
    (h0 : 0 ≤ p) (h1 : p ≤ 1) : (p * k) ^ 2 ≤ 2 * 10 ^ 44 * (ℛ ι p).ex (fun ρ => Lxor (f ↾ ρ)) + 8 * k := by
  have each (ρ : Restriction ι) : (p * k) ^ 2 ≤ 2 * 10 ^ 44 * Lxor (f ↾ ρ) +
      2 * ((#(fixedTo true ρ) - (1 - p) * k) ^ 2 + (#(fixedTo false ρ) - (1 - p) * k) ^ 2) := by
    obtain ⟨m, ones, zeros, deviation⟩ : ∃ m, #(fixedTo true ρ) ≤ m ∧ #(fixedTo false ρ) ≤ m ∧
        (m - (1 - p) * k) ^ 2 ≤ (#(fixedTo true ρ) - (1 - p) * k) ^ 2 + (#(fixedTo false ρ) - (1 - p) * k) ^ 2 :=
      (le_total #(fixedTo true ρ) #(fixedTo false ρ)).elim (⟨_, ·, le_rfl, le_add_of_nonneg_left (sq_nonneg _)⟩)
        (⟨_, le_rfl, ·, le_add_of_nonneg_right (sq_nonneg _)⟩)
    rcases le_total m k with h | h
    · have left := jump.sq_le_Lxor_restrict (ρ := ρ) (r := k - m) (by omega) (by omega)
      rw [Nat.cast_sub h] at left
      linarith [sq_nonneg (k - m - (m - (1 - p) * k))]
    · have h : (k : ℝ) ≤ m := by exact_mod_cast h
      linarith [pow_le_pow_left₀ (by positivity) (show p * k ≤ m - (1 - p) * k by linarith) 2, sq_nonneg (p * k),
        (Lxor (f ↾ ρ)).cast_nonneg (α := ℝ)]
  have h := (ℛ ι p).const_le_ex each
  simp only [Law.ex_add, Law.ex_const_mul] at h
  linarith [ex_deviation_sq_le card h0 h1 true, ex_deviation_sq_le card h0 h1 false]

end Majority
