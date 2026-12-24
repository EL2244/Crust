import TweakableRounds.Sampling.Backward

/-! # Prescribed entries and states (Definition 7.1) -/

noncomputable section
namespace TweakableRounds
open Finset Equiv Setting

/-- Some entries of the S-boxes, and one state for each query in `Λ`. -/
structure Constraint (τ : Setting) where
  /-- The outputs of the prescribed entries of round `i`. -/
  Z : ℕ → Finset τ.X
  /-- The input that is prescribed for each of these outputs. -/
  input : ℕ → τ.X → τ.X
  Λ : Finset τ.ι
  /-- A query `ℓ ∈ Λ` is to have `state ℓ` in `round ℓ`. -/
  round : τ.ι → ℕ
  state : τ.ι → τ.State

/-- The reward for a prescribed entry, slightly less than the number of blocks. -/
def Setting.α (τ : Setting) : ℝ := (1 - 2 * τ.ε) * τ.N

/-- The reward for a prescribed state, slightly less than the number of states. -/
def Setting.ρ (τ : Setting) : ℝ := (1 - τ.ε) * (1 - 2 * τ.ε) * τ.N ^ τ.w

theorem Setting.one_sub_two_ε_pos (τ : Setting) : 0 < 1 - 2 * τ.ε := by linarith [τ.ε_le]
theorem Setting.α_pos (τ : Setting) : 0 < τ.α := mul_pos τ.one_sub_two_ε_pos τ.N_pos
theorem Setting.ρ_pos (τ : Setting) : 0 < τ.ρ := mul_pos (mul_pos τ.one_sub_ε_pos τ.one_sub_two_ε_pos) (pow_pos τ.N_pos _)

namespace Constraint

variable {τ : Setting} {o : Outcome τ} (C : Constraint τ) (h : History o)

/-- The number `z` of prescribed entries. -/
def size : ℕ := ∑ i ∈ Icc 1 τ.r, #(C.Z i)

/-- Only a few entries are prescribed. -/
structure Small : Prop where
  card_le : ∀ i, #(C.Z i) ≤ τ.w * τ.q
  size_le : C.size ≤ (τ.r + 1) ^ 2 * τ.w

/-- The history has not contradicted the constraint. -/
structure Consistent : Prop where
  /-- Together with the known entries, the prescribed ones form a partial permutation. -/
  extendable : ∀ i ∈ Icc 1 τ.r, ∃ π : Perm τ.X, AgreeOn (h.known i) (h.S i) π ∧ ∀ b ∈ C.Z i, π.symm b = C.input i b
  /-- Those that have appeared are backward entries. -/
  backward : ∀ i ∈ Icc 1 τ.r, ∀ b ∈ C.Z i, b ∉ τ.asked i ∧ b ∉ h.left i
  /-- A completed query in `Λ` came to its prescribed state on its backward path, after a round in which it collided with
  nothing. -/
  states : ∀ ℓ ∈ C.Λ, ℓ ∈ h.done → o.m ℓ ≤ C.round ℓ ∧ h.state ℓ (C.round ℓ) = C.state ℓ ∧
    ∃ i, C.round ℓ < i ∧ i ≤ τ.r ∧ h.NonColliding ℓ i ∧ ¬Hits (C.Z i) (h.state ℓ i)

open Classical in
/-- The variable `M` of equation (7.1): the fortune of a gambler who bets on the constraint at slightly unfair odds. -/
def fortune : ℝ :=
  if C.Consistent h then τ.α ^ (∑ i ∈ Icc 1 τ.r, #(C.Z i ∩ h.known i)) * τ.ρ ^ #(C.Λ ∩ h.done) else 0

theorem fortune_nonneg : 0 ≤ C.fortune h := by
  rw [fortune]
  split_ifs
  exacts [mul_nonneg (pow_nonneg τ.α_pos.le _) (pow_nonneg τ.ρ_pos.le _), le_rfl]

end Constraint
end TweakableRounds
