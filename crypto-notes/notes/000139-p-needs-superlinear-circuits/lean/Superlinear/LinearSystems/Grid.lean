import Superlinear.Definitions
import Shared.Complexity.Bits.Basic

/-! # Bits are cheaper to permute than words (Lemma 21.2)

Let `Y` and `Z` be tall matrices with `m` columns, and let `π` permute the rows. To apply the small matrix
`M = ∑ i, Y i ⊗ Z (π i)` to a vector `x`, it is enough to compute the column of bits `Z x`, permute it, and multiply by
`Yᵀ`. (The paper's block is the transpose of this one, plus an offset.)

The paper writes this computation as a straight-line program. We lay it out on a grid of the shape of `Y`, with six
unknowns in each cell, so that the matrix of the equations has a closed form. The vector `x` enters at the top. Each row
computes its bit of `Z x` from left to right. On their way back the bits pass through a switching network for `π`, whose
layer `l` lies in column `l`. Each row then spreads its new bit to the right, and the columns add up `M x` from the
bottom to the top. -/

noncomputable section
namespace Superlinear.LinearSystems
open Complexity Finset

/-- Where `p` is taken by `count` layers of a network, starting with the layer `first`. -/
def route {P : Type} (step : ℕ → P → P) (first count : ℕ) (p : P) : P :=
  (List.range' first count).foldl (fun p l => step l p) p

theorem route_succ {P : Type} (step : ℕ → P → P) (first count : ℕ) (p : P) :
    route step first (count + 1) p = step (first + count) (route step first count p) := by
  simp [route, List.range'_1_concat]

theorem route_add {P : Type} (step : ℕ → P → P) (a b : ℕ) (p : P) :
    route step 0 (a + b) p = route step a b (route step 0 a p) := by
  rw [route, ← List.range'_append_1, List.foldl_append, zero_add, route, route]

/-- The six unknowns of a cell. -/
inductive Track
  /-- A coordinate of `x`, on its way down a column. -/
  | input
  /-- A partial sum of a bit of `Z x`, on its way to the right. -/
  | rowSum
  /-- A bit of `Z x` that enters a switch, on its way back to the left. -/
  | entering
  /-- A bit that leaves a switch. -/
  | leaving
  /-- A permuted bit, on its way to the right. -/
  | permuted
  /-- A partial sum of a coordinate of `M x`, on its way up a column. -/
  | columnSum
  deriving DecidableEq

/-- The coefficients of a grid with `m` columns: the two tall matrices, and the switches. -/
structure Grid (rows m : ℕ) where
  Y : ℕ → ℕ → F2
  Z : ℕ → ℕ → F2
  /-- Layer `l` of the network connects row `i` on its left to row `step l i` on its right. -/
  step : ℕ → ℕ → ℕ
  step_lt : ∀ l i, step l i < rows

namespace Grid
variable {rows m : ℕ} (G : Grid rows m)

/-- The matrix `M`. -/
def block (l l' : ℕ) : F2 := ∑ i ∈ range rows, G.Y i l * G.Z (route G.step 0 m i) l'

/-- How each unknown of the cell in row `i` and column `l` is computed from the values `ξ` of its neighbors. -/
def rule (ξ : ℕ → ℕ → Track → F2) (i l : ℕ) : Track → F2
  | .input => if i = 0 then ξ i l .input + ξ i l .columnSum else ξ (i - 1) l .input
  | .rowSum => (if l = 0 then 0 else ξ i (l - 1) .rowSum) + G.Z i l * ξ i l .input
  | .entering => if l + 1 = m then ξ i l .rowSum else ξ i (l + 1) .leaving
  | .leaving => ξ (G.step l i) l .entering
  | .permuted => if l = 0 then ξ i l .leaving else ξ i (l - 1) .permuted
  | .columnSum => ξ (i + 1) l .columnSum + G.Y i l * ξ i l .permuted

/-- The unknowns obey the rules, and those below the grid are zero. In the top row the input cancels from its own
equation, which then says that the column sum is `y l`. -/
structure Obeys (ξ : ℕ → ℕ → Track → F2) (y : ℕ → F2) : Prop where
  rule : ∀ i < rows, ∀ l < m, ∀ τ, ξ i l τ = G.rule ξ i l τ + if i = 0 ∧ τ = .input then y l else 0
  below : ∀ i, rows ≤ i → ∀ l < m, ∀ τ, ξ i l τ = 0

namespace Obeys
variable {G} {ξ : ℕ → ℕ → Track → F2} {y : ℕ → F2} {i l : ℕ} (h : G.Obeys ξ y)
include h

theorem rule_of_ne (hi : i < rows) (hl : l < m) (τ : Track) (ne : τ ≠ .input := by decide) :
    ξ i l τ = G.rule ξ i l τ := by
  rw [h.rule i hi l hl, ite_eq_right fun both => ne both.2, add_zero]

/-! ## The values of the unknowns

We follow the six tracks in turn. The inputs of the top row are the vector `x`. -/

/-- Every row sees `x`. -/
theorem input (hi : i < rows) (hl : l < m) : ξ i l .input = ξ 0 l .input := by
  induction i with
  | zero => rfl
  | succ i ih => simpa [Grid.rule, ih (by omega)] using h.rule _ hi l hl .input

/-- Row `i` adds up its bit of `Z x`. -/
theorem rowSum (hi : i < rows) (hl : l < m) : ξ i l .rowSum = ∑ l' ∈ range (l + 1), G.Z i l' * ξ 0 l' .input := by
  induction l with
  | zero => simp [h.rule_of_ne hi hl .rowSum, Grid.rule, h.input hi hl]
  | succ l ih =>
    rw [h.rule_of_ne hi hl .rowSum, sum_range_succ, ← ih (by omega), ← h.input hi hl]
    rfl

/-- The bit that enters layer `l` has come through the `c` layers on its right. -/
theorem entering (hi : i < rows) {c : ℕ} (hl : l + 1 + c = m) :
    ξ i l .entering = ∑ l' ∈ range m, G.Z (route G.step (l + 1) c i) l' * ξ 0 l' .input := by
  induction c generalizing i l with
  | zero =>
    rw [h.rule_of_ne hi (by omega) .entering, Grid.rule, ite_eq_left hl, h.rowSum hi (by omega), show l + 1 = m from hl]
    rfl
  | succ c ih =>
    rw [h.rule_of_ne hi (by omega) .entering, Grid.rule, ite_eq_right (by omega), h.rule_of_ne hi (by omega) .leaving]
    exact ih (G.step_lt _ _) (by omega)

/-- The bit that leaves layer `l` has come through this layer too. -/
theorem leaving (hi : i < rows) (hl : l < m) :
    ξ i l .leaving = ∑ l' ∈ range m, G.Z (route G.step l (m - l) i) l' * ξ 0 l' .input := by
  rw [h.rule_of_ne hi hl .leaving, show m - l = m - l - 1 + 1 by omega]
  exact h.entering (G.step_lt _ _) (by omega)

/-- Every cell of row `i` sees the bit `(Z x) (π i)`. -/
theorem permuted (hi : i < rows) (hl : l < m) :
    ξ i l .permuted = ∑ l' ∈ range m, G.Z (route G.step 0 m i) l' * ξ 0 l' .input := by
  induction l with
  | zero => exact (h.rule_of_ne hi hl .permuted).trans (h.leaving hi hl)
  | succ l ih => exact (h.rule_of_ne hi hl .permuted).trans (ih (by omega))

/-- The sum at row `i` has the terms of the `c` rows from there to the bottom. -/
theorem columnSum (hl : l < m) {c : ℕ} (hi : i + c = rows) :
    ξ i l .columnSum = ∑ j ∈ range c, G.Y (i + j) l * ξ (i + j) l .permuted := by
  induction c generalizing i with
  | zero => rw [h.below i (by omega) l hl, sum_range_zero]
  | succ c ih =>
    rw [h.rule_of_ne (by omega) hl .columnSum, Grid.rule, ih (by omega), sum_range_succ']
    simp only [Nat.add_assoc, Nat.add_comm 1, Nat.add_zero]

/-- The inputs in the top row solve `M x = y`. -/
theorem solves (hrows : 0 < rows) (hl : l < m) : ∑ l' ∈ range m, G.block l l' * ξ 0 l' .input = y l := by
  have top : ξ 0 l .columnSum = y l := by
    have cancel : ∀ x s y : F2, x = x + s + y → s = y := by decide
    exact cancel _ _ _ (h.rule 0 hrows l hl .input)
  rw [← top, h.columnSum hl (Nat.zero_add rows)]
  simp only [block, sum_mul, Nat.zero_add]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => by simp only [h.permuted (mem_range.1 hi) hl, mul_sum, mul_assoc]

/-- The inputs in the top row determine all unknowns. -/
theorem vanishes (zero : ∀ l < m, ξ 0 l .input = 0) (i : ℕ) (hl : l < m) (τ : Track) : ξ i l τ = 0 := by
  rcases Nat.lt_or_ge i rows with hi | below
  swap
  · exact h.below i below l hl τ
  have products (i : ℕ) {c : ℕ} (hc : c ≤ m) : ∑ l' ∈ range c, G.Z i l' * ξ 0 l' .input = 0 :=
    sum_eq_zero fun l' hl' => by rw [zero l' ((mem_range.1 hl').trans_le hc), mul_zero]
  cases τ with
  | input => rw [h.input hi hl, zero l hl]
  | rowSum => rw [h.rowSum hi hl, products _ hl]
  | entering => rw [h.entering hi (Nat.add_sub_cancel' hl), products _ le_rfl]
  | leaving => rw [h.leaving hi hl, products _ le_rfl]
  | permuted => rw [h.permuted hi hl, products _ le_rfl]
  | columnSum =>
    refine (h.columnSum hl (Nat.add_sub_cancel' hi.le)).trans (sum_eq_zero fun j hj => ?_)
    have := mem_range.1 hj
    rw [h.permuted (by omega) hl, products _ le_rfl, mul_zero]

end Obeys
end Grid
end Superlinear.LinearSystems
