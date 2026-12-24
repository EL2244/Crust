import Mathlib
import Shared.Complexity.Definitions.Bits

/-!
# Counting subfunctions: the weights

We will split the parameters into cases, just far enough that each wire carries a fixed function `y` of the variables up to
a sign, or else a constant. What is still open about a wire has a weight. This file lists the weights, and checks that
passing a gate multiplies the total weight of the cases by at most `1.5875`, which is just above `2^(2/3)`.

The tight case is the tree of the base code. XOR with a parameter frees the sign of a wire, at the weight `1.5875`. An AND
of two such wires needs four cases, and `1.5875³ ≥ 4`.
-/

namespace ConcreteGap.Subfunctions
open Complexity Finset

/-- What is known about the sign with which a wire carries its function. -/
inductive Sign
  /-- The wire is always constant. -/
  | absent
  /-- The sign is the same throughout the case. -/
  | known
  /-- It is one of a list of open signs, which other wires may share. -/
  | shared
  /-- Nothing is known. -/
  | free
  deriving DecidableEq

instance : Fintype Sign := ⟨{.absent, .known, .shared, .free}, fun m => by cases m <;> decide⟩

/-- The factor for a gate, and also for each sign in the list. -/
def base : ℚ := 1.5875

/-- A wire whose shared sign becomes known gets lighter by this factor. -/
def discount : ℚ := 0.945

/-- The weight of one use of a wire that may also carry `n` constants. The use is `exact` unless a parameter is about to be
added to it, which makes its sign irrelevant. -/
def weight (exact : Bool) (m : Sign) (n : ℕ) : ℚ :=
  let row : List ℚ := match exact, m with
    | true, .absent => [0, 0.6667, 1.0583]
    | true, .known => [0.945, 1.5, 2]
    | true, .shared => [1, 1.5875, 2.492]
    | true, .free => [1.5875, 2.492, 2.492]
    | false, .absent => [0, 0.6667, 0.889]
    | false, _ => [1, 1.57, 1.89]
  row.getD n 0

/-- This use needs its sign to be in the list. -/
def listed (exact : Bool) (m : Sign) : Bool := exact && m = .shared

/-- The weight of a use, with the factor for its sign unless that is `held` in the list already. -/
def price (exact : Bool) (m : Sign) (n : ℕ) (held : Bool) : ℚ := weight exact m n * if listed exact m && !held then base else 1

theorem one_le_base : 1 ≤ base := by decide +kernel

theorem base_pos : 0 < base := by decide +kernel

theorem discount_pos : 0 < discount := by decide +kernel

theorem weight_nonneg : ∀ exact m (C : Finset F2), 0 ≤ weight exact m #C := by decide +kernel

/-- Up to negations, a gate is an AND (`true`) or an XOR (`false`). -/
def gateOp (isAnd : Bool) (u v : F2) : F2 := if isAnd then u * v else u + v

theorem gateOp_comm : ∀ isAnd u v, gateOp isAnd u v = gateOp isAnd v u := by decide

theorem exists_gateOp : ∀ op : F2 → F2 → F2,
    ∃ (isAnd i j : Bool) (α β γ : F2), ∀ u v, op u v = gateOp isAnd (cond i u v + α) (cond j u v + β) + γ := by
  decide +kernel

/-- The sign of a gate that passes on its first argument, because the second is a constant in `C`. -/
def passedSign (isAnd : Bool) (m : Sign) (C : Finset F2) : Sign :=
  if isAnd then (if 1 ∈ C then m else .absent) else if m = .absent ∨ #C = 0 then .absent else if #C = 1 then m else .free

/-- The constants that the gate may carry. -/
def constants (isAnd : Bool) (m₁ m₂ : Sign) (C₁ C₂ : Finset F2) : Finset F2 :=
  {c | (∃ u ∈ C₁, ∃ v ∈ C₂, gateOp isAnd u v = c) ∨ (isAnd ∧ c = 0 ∧ (m₁ ≠ .absent ∧ 0 ∈ C₂ ∨ m₂ ≠ .absent ∧ 0 ∈ C₁))}

/-- The possible signs of the two arguments, if neither is constant. -/
def signPairs (m₁ m₂ : Sign) (same : Bool) : Finset (F2 × F2) :=
  {s | m₁ ≠ .absent ∧ m₂ ≠ .absent ∧ (m₁ = .known → s.1 = 0) ∧ (m₂ = .known → s.2 = 0) ∧ (same → s.1 = s.2)}

/-- The total weight of the cases after a gate. If neither argument is constant, we branch on their signs, which leave the
list; for an XOR we may leave them open. Otherwise the gate passes on an argument, or it is constant, and we join that case to
one of the two others. The flags say which signs other wires hold in the list, and whether the two signs are the same. -/
def gateCost (isAnd exact : Bool) (m₁ m₂ : Sign) (C₁ C₂ : Finset F2) (held₁ held₂ same : Bool) : ℚ :=
  let branch := #(signPairs m₁ m₂ same) * ((discount / base) ^ (held₁.toNat + (held₂ && !same).toNat) * weight exact .known 0)
  let first (n : ℕ) := price exact (passedSign isAnd m₁ C₂) n held₁
  let second (n : ℕ) := price exact (passedSign isAnd m₂ C₁) n held₂
  let n := #(constants isAnd m₁ m₂ C₁ C₂)
  (if isAnd then branch else min branch (weight exact .free 0)) + min (first n + second 0) (first 0 + second n)

/-- A gate whose second argument is a parameter. -/
theorem gateCost_parameter : ∀ isAnd exact m C held, held ≤ listed (isAnd && exact) m →
    gateCost isAnd exact m .absent C univ held false false ≤ base * price (isAnd && exact) m #C held := by
  decide +kernel

set_option synthInstance.maxSize 10000000 in
/-- A gate with two arguments that depend on the variables. -/
theorem gateCost_wires : ∀ m₁ m₂ held₁, held₁ ≤ listed true m₁ → ∀ held₂, held₂ ≤ listed true m₂ →
    ∀ same, same ≤ (listed true m₁ && listed true m₂ && held₁ == held₂) → ∀ isAnd exact C₁ C₂,
      gateCost isAnd exact m₁ m₂ C₁ C₂ held₁ held₂ same ≤
        base * (price true m₁ #C₁ (held₁ || same) * price true m₂ #C₂ held₂) := by
  decide +kernel

end ConcreteGap.Subfunctions
