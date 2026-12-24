import Shared.Complexity.Math.Sizes
import VariableDensity.Reduction.AllLocks
import VariableDensity.Reduction.Parameters

/-!
# The count (Sections 4.5, 4.6 and 4.8)

The sizes of the actual objects of the reduction are within what the parameters allow. Each is a product of names, guesses
and strings with a *small* factor, which is a polynomial in the parameters that `Q` bounds.
-/

noncomputable section
namespace VariableDensity.Parameters
open Complexity Cryptography Stacks

variable {γ L : ℝ} {N w D : ℕ} (p : Parameters γ N w D L)

instance : NeZero p.g := ⟨(Nat.pos_of_mul_pos_left (p.w_pos.trans_le p.blocks)).ne'⟩
instance : NeZero p.R := ⟨p.copies.1.ne'⟩
instance : NeZero p.a := ⟨fun zero => by have := p.short.1; have := p.w_pos; rw [zero] at *; omega⟩

/-- A phase has `m + 1` rounds, one for each copy in a lock. -/
def m : ℕ := Fintype.card (Copy p.g p.a p.l p.R) - 1

theorem rounds : Fintype.card (Copy p.g p.a p.l p.R) = p.m + 1 :=
  (Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨((⟨0, p.masks.1⟩, 0), 0)⟩)).symm

/-- The entries of a row. -/
abbrev Entry : Type := Node (Time p.n p.m) (State (Guess p.g p.a) (ZMod (p.R + 1)) p.n w p.l) p.l × Guess p.g p.a

theorem card_entry : Fintype.card p.Entry = secretWeight p.n p.m w p.l *
    (2 * (p.R + 1) * (w * p.l + 1) * Fintype.card (Guess p.g p.a) ^ 2 * (2 ^ p.l) ^ 2) := by
  simp only [secretWeight, Fintype.card_prod, Node.card, State.card, ZMod.card]
  ring

theorem le_Q : 32 ≤ p.Q ∧ w ≤ p.Q ∧ p.l ≤ p.Q ∧ p.a ≤ p.Q ∧ p.R ≤ p.Q := by
  have := p.small
  have := p.short
  have := p.w_pos
  have := Nat.le_mul_of_pos_left p.l p.w_pos
  have := Nat.le_mul_of_pos_right w p.masks.1
  have := Nat.lt_two_pow_self (n := p.a + 3)
  have : 2 ^ (p.a + 3) = 4 * 2 ^ (p.a + 1) := by ring
  omega

/-- Shows that a factor is small, which means at most `Q ^ 20`. -/
local macro "small_factor " p:term : tactic => `(tactic| (
  obtain ⟨large, _, _, _, _⟩ := le_Q $p
  obtain ⟨_, _, _, _, _⟩ := small $p
  simp only [Time.card, ← rounds, entryCost, ballotCost, majorities, card_name, Fintype.card_prod, Fintype.card_fin]
  monomial_bound large))

/-- A product fits into a row if it has a small factor, the names of the keys in transit, two guesses and two strings. -/
theorem fits {factor : ℕ} (small : factor ≤ p.Q ^ 20) (names guesses strings : ℕ)
    (few : names ≤ p.n + 1 ∧ guesses ≤ 2 ∧ strings ≤ 2 := by omega) :
    factor * (w * p.l + 1) ^ names * Fintype.card (Guess p.g p.a) ^ guesses * (2 ^ p.l) ^ strings ≤ N := by
  have := card_guess_le p.g p.a
  refine le_trans ?_ p.length
  gcongr <;> first | exact Nat.one_le_two_pow | omega

/-! ## The secret -/

theorem weight_mul_le : secretWeight p.n p.m w p.l * w ≤ p.Q ^ 20 * (w * p.l + 1) ^ (p.n + 1) := by
  rw [secretWeight, mul_right_comm]
  exact Nat.mul_le_mul_right _ (by small_factor p)

/-- `u ≤ N ^ γ`. -/
theorem weight_le : secretWeight p.n p.m w p.l ≤ (N : ℝ) ^ γ :=
  (Nat.cast_le.2 ((Nat.le_mul_of_pos_right _ p.w_pos).trans p.weight_mul_le)).trans p.weight

/-- The masks of the secret have noise of rate at most `u w 2 ^ (-l) ≤ N ^ (γ - 1/2)` in all. -/
theorem noise_le {χ : Law F2} (rare : χ.mass 1 ≤ w / 2 ^ p.l) :
    (noiseSum χ (secretWeight p.n p.m w p.l)).mass 1 ≤ (N : ℝ) ^ (γ - 1 / 2) := by
  refine (noiseSum_rate _ _).trans ((mul_le_mul_of_nonneg_left rare (Nat.cast_nonneg _)).trans ?_)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), ← Nat.cast_mul]
  exact (Nat.cast_le.2 p.weight_mul_le).trans p.noise

theorem weight_le_card : secretWeight p.n p.m w p.l ≤ Fintype.card p.Entry :=
  p.card_entry ▸ Nat.le_mul_of_pos_right _ (by positivity)

/-! ## The rows and the locks -/

/-- A whole row is computed by `N` gates. -/
theorem row_cost : Fintype.card p.Entry * entryCost w p.l ≤ N := by
  have small : Fintype.card (Time p.n p.m) * 2 * (p.R + 1) * (w * p.l + 1) * entryCost w p.l ≤ p.Q ^ 20 := by small_factor p
  rw [card_entry, secretWeight]
  linarith only [p.fits small (p.n + 1) 2 2]

/-- `n₀ ≤ N / 2`. -/
theorem length_le : Fintype.card p.Entry * 2 ≤ N := (Nat.mul_le_mul_left _ (by unfold entryCost; omega)).trans p.row_cost

/-- The locks are computed by `N` gates from `N` samples. -/
theorem locks_cost : allLocksCost p.n w p.l p.g p.a p.R ≤ N := by
  have small : (p.n + 1) ^ 2 * (w * p.l + 1) * (p.m + 1) * 2 ^ (p.a + 3) * ballotCost (p.n + 1) p.g p.a ≤ p.Q ^ 20 := by
    small_factor p
  rw [allLocksCost, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, card_name, lockCost, p.rounds]
  linarith only [p.fits small 0 2 0]

/-! ## The losses -/

/-- Pseudorandomness is used at most `N` times, and at most `N` majorities have to be right. -/
theorem advantage_le : (2 * Fintype.card (Time p.n p.m × Guess p.g p.a × Str p.l) + 1) * (2 : ℝ) ^ (-L) +
    majorities p.n w p.l p.g p.a * Real.exp (-(p.R / 8)) ≤ 2 * N * 2 ^ (-L) := by
  have keys : 2 * Fintype.card (Time p.n p.m × Guess p.g p.a × Str p.l) + 1 ≤ N := by
    have small : 3 * Fintype.card (Time p.n p.m) ≤ p.Q ^ 20 := by small_factor p
    have pos := Fintype.card_pos_iff (α := Time p.n p.m × Guess p.g p.a × Str p.l).2 ⟨(.last, 0, 0)⟩
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card] at pos ⊢
    linarith only [pos, p.fits small 0 1 1]
  have votes : majorities p.n w p.l p.g p.a ≤ N := by
    simpa using p.fits (factor := majorities p.n w p.l p.g p.a) (by small_factor p) 0 0 0
  calc _ ≤ N * (2 : ℝ) ^ (-L) + N * 2 ^ (-L) := by gcongr; exacts [mod_cast keys, p.copies.2]
    _ = _ := by ring

end VariableDensity.Parameters
