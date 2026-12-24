import Superlinear.Levels.Flatten
import Superlinear.Routing.Exceptions

/-! # A program for the shift (Lemma 18.10, Shifts)

The shift between the two phases has to move whole words across the array, with no predictor to help. It can, because
its offsets are simple. An address is a cell in `Γ` and a place of `n` bits in that cell. An offset that comes from a
seed is one step in a direction from a small set `Ξ`, and any move within the cell. So the labels keep the promise of
Lemma 17.7, which routes them in three hops. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
set_option synthInstance.maxSize 4096
variable {O : Oracle} {U Γ Ξ Υ ω : Type} [Fintype U] [DecidableEq U] [Nonempty U] [AddCommGroup Γ] [AddCommGroup Ξ]
  [Strings Γ] [Strings Ξ] [Strings Υ] [LinearBits Γ] [LinearBits Ξ] [Fintype Γ] [Fintype Ξ] [Fintype Υ] [DecidableEq Γ]
  [DecidableEq Ξ] [DecidableEq Υ] [Strings ω] {N n κ w v t c s : ℕ} {ε : ℝ}

/-- **The shift makes a constant number of passes over its words**, which have fewer than `v` bits. A pass within the
cells costs `κ` for each bit, a step costs `s` gates, and sparse mail costs `c`. The mail takes the `t` exceptional
items and at most `t` that overflow. -/
theorem runs_shift (M : Multiprefix O N (n + 2) κ w) (D : Directions Γ Ξ Υ ε) (circuit : HasCirc D.step s)
    (sparse : SendsSparsely O U (len (Γ × Word n)) (2 * (2 * t)) v c) (batch : N ∣ Fintype.card U)
    (few : 2 * len Ξ + len Υ ≤ n) (overflow : ε * Fintype.card Ξ * Fintype.card (U × Γ × Word n) ≤ t) (wide : w ≤ v)
    (addresses : len Γ ≤ v) (fits : len ω < v) :
    Runs O 1 (shift t fun seed : Ξ × Word n => (D.step seed.1, seed.2) : (U × Γ × Word n → ω) → _)
      (c + Fintype.card (U × Γ × Word n) * (4100 * (κ * v) + 2 * s + 2 * O.guessPrice)) := by
  obtain ⟨F, routing, routes⟩ := routing_in_three_hops M D sparse batch few overflow wide addresses fits
  -- The seed of an item gives its direction, and its offset gives its label.
  have input : HasCirc (fun ((X, exceptional, coins) :
      (U × Γ × Word n → ω) × (U × Γ × Word n → Bool) × (U × Γ × Word n → (Ξ × Word n) × Γ × Word n)) =>
        (exceptional, fun i => (coins i).1.1, fun i : U × Γ × Word n =>
          i.2 + masks (fun seed : Ξ × Word n => (D.step seed.1, seed.2)) exceptional coins i, X))
      (Fintype.card (U × Γ × Word n) * (s + 4 * (len Γ + n))) := by
    unfold masks
    gates
    linarith
  -- Average over the signed measure, by Lemma 18.1(c).
  refine ((routing.pre _ input).nearlyUniform t _ _ fun X exceptional coins Y fewExceptions => ?promise).le ?cost
  case promise => exact routes _ _ _ X ⟨fewExceptions, fun i regular => by simp [masks, regular]⟩ Y
  case cost =>
    have short : s + 8 * len Ξ + 12 * len Γ + 20 * n + 26 ≤ 100 * v + 2 * s := by have := M.wide; omega
    have small := Nat.mul_le_mul_left (Fintype.card (U × Γ × Word n)) short
    have pos := Fintype.card_pos (α := U × Γ × Word n)
    have unit := (M.units wide (Fintype.card (U × Γ × Word n))).1
    lengths at small pos unit ⊢
    linarith only [small, pos, unit]

end Superlinear.Recursion
