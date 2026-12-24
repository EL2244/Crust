import Mathlib

/-! # Upper bounds that the kernel can compute -/

noncomputable section
namespace EkexMemory
open Real

/-- Rounds up to a multiple of 2⁻¹⁰⁰. -/
def up (x : ℚ) : ℚ := mkRat (x.num * 2 ^ 100 / x.den + 1) (2 ^ 100)

theorem le_up (x : ℚ) : (x : ℝ) ≤ up x := by
  have pos : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have := (Int.lt_ediv_add_one_mul_self (x.num * 2 ^ 100) (Int.natCast_pos.2 x.den_pos)).le
  rw [up, Rat.mkRat_eq_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_def x, div_le_div_iff₀ pos (by positivity)]
  exact_mod_cast this

/-- Five steps of Newton's method. Nothing is proved about it. -/
def guessRoot (n : ℕ) : ℕ :=
  let more (k e : ℕ) := cond ((n.shiftRight (e.add k)).beq 0) e (e.add k)
  let digits := more 2 <| more 4 <| more 8 <| more 16 <| more 32 <| more 64 <| more 128 <| more 256 <| more 512 <| more 1024 <| more 2048 0
  let step (g : ℕ) := (g.add (n.div g)).div 2
  step (step (step (step (step (Nat.shiftLeft 2 (digits.div 2))))))

/-- An upper bound on the square root: the mean of any positive `g` and `x / g` is one. -/
def root (x : ℚ) : ℚ :=
  let g : ℚ := mkRat (guessRoot (x.num.natAbs * 2 ^ 200 / x.den) + 1 : ℕ) (2 ^ 100)
  up ((g + x / g) / 2)

theorem sqrt_le_root {x : ℚ} {y : ℝ} (nonneg : 0 ≤ y) (le : y ≤ x) : √y ≤ root x := by
  refine le_trans ?_ (le_up _)
  generalize guessRoot _ = n
  have pos : (0 : ℝ) < (mkRat (n + 1 : ℕ) (2 ^ 100) : ℚ) := by rw [Rat.mkRat_eq_div]; push_cast; positivity
  generalize mkRat _ _ = g at pos ⊢
  have : 2 * √y - g ≤ x / g := by rw [le_div_iff₀ pos]; nlinarith [sq_nonneg (√y - g), sq_sqrt nonneg]
  push_cast; linarith

theorem sqrt_natCast_le_root (n : ℕ) : √n ≤ root n := sqrt_le_root n.cast_nonneg (by simp)

end EkexMemory
