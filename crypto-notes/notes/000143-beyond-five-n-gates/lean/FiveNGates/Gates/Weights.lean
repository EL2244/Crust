import FiveNGates.Definitions

/-!
# One AND gate: the weights of Table 1

An AND gate computes the product `π = y z` of its two arguments, up to negations. Its three wires cannot all be fair and
independent coins, and the weights say how to cash this in. An argument from another AND gate, a *child*, brings that
gate's weights with it. An *external* argument has the weight `κ = 1.035`, and each fair coin among the arguments earns
a further factor `λ = 1.019`.

There are finitely many kinds of gate, and Lean checks each claim for all of them, in rational arithmetic.
-/

namespace FiveNGates

open Finset

/-- Where an argument comes from. A child is described by its row in the table, and by the bit that is added to its
product. -/
inductive Source
  | external
  | child (heavy : Bool) (negation : F2)
  deriving DecidableEq, Fintype

/-- All that matters about an AND gate. -/
structure Shape where
  /-- The changes of `(y, z)` that can be made without changing the earlier AND gates. -/
  flips : Finset (F2 × F2)
  /-- The sources of `y` and `z`. -/
  (left right : Source)
  /-- The output does not enter an AND gate. -/
  top : Bool

/-- The weight `w₀` or `w₁` of a gate that is a child. -/
def childWeight (heavy : Bool) (π : F2) : ℚ :=
  if heavy then if π = 0 then 1.34 else 0.64 else if π = 0 then 1.19 else 0.83

/-- The number `Y_y` of the paper: the weight that an argument with the value `y` brings with it. -/
def Source.weight : Source → F2 → ℚ
  | external, _ => 1.035
  | child heavy negation, y => childWeight heavy (y + negation)

namespace Shape

variable (s : Shape)

/-- The source of the first or second argument. -/
def source (i : Bool) : Source := bif i then s.right else s.left

/-- The flips form a group, and do not change an argument that comes from a child. -/
def Valid : Prop :=
  0 ∈ s.flips ∧ (∀ d ∈ s.flips, ∀ d' ∈ s.flips, d + d' ∈ s.flips) ∧
    ∀ i, s.source i ≠ .external → ∀ d ∈ s.flips, (bif i then d.2 else d.1) = 0

/-- The first or second argument is a fair coin, given everything before it. -/
def fair : Bool → Bool
  | false => ∃ d ∈ s.flips, d.1 ≠ 0
  | true => (0, 1) ∈ s.flips

/-- The number of fair coins among the arguments. -/
def rank : ℕ := (s.fair false).toNat + (s.fair true).toNat

/-! ## The table -/

/-- The last row of the table: positive rank and no children. -/
def heavy : Bool := (∃ d ∈ s.flips, d ≠ 0) ∧ ∀ i, s.source i = .external

/-- The weights of a top gate are `1 + tilt` and `1 - tilt`. -/
def tilt : ℚ := if s.heavy then 0.30 else if s.rank = 0 then 0.25 - 0.05 * #{i | s.source i ≠ .external} else 0.25

/-- Table 1: the weight `w_π` of the gate when its product is `π`. -/
def weight (π : F2) : ℚ := if s.top then if π = 0 then 1 + s.tilt else 1 - s.tilt else childWeight s.heavy π

/-! ## The code for the two arguments -/

/-- Three steps of Newton's method for the square root. -/
def nearRoot (x : ℚ) : ℚ :=
  let step (r : ℚ) := (r + x / r) / 2
  step (step (step 1))

/-- The geometric mean of the weights over the flips. It only serves to choose a code, so for rank one an approximate
square root will do, and for rank two any constant will do. -/
def meanWeight (y z : F2) : ℚ :=
  let x := ∏ d ∈ s.flips, s.weight ((y + d.1) * (z + d.2))
  if s.rank = 1 then nearRoot x else x

/-- The code gives `(y, z)` a probability proportional to this. These are the terms of the sums in (9.2). -/
def term (y z : F2) : ℚ := s.left.weight y * s.right.weight z / s.meanWeight y z

/-- The probability that the code gives to the value `b` of the first argument, or of the second if the first is `y`. -/
def chance (y b : F2) : Bool → ℚ
  | false => (s.term b 0 + s.term b 1) / (s.term 0 0 + s.term 0 1 + (s.term 1 0 + s.term 1 1))
  | true => s.term y b / (s.term y 0 + s.term y 1)

/-- The logarithm of this is the gate's balance on the arguments `p`: what the code saves on them and the weight that
the gate passes on, minus the weights that it receives and `log λ` for each fair coin. -/
def balance (p : F2 × F2) : ℚ :=
  2 * s.chance p.1 p.1 false * (2 * s.chance p.1 p.2 true) * s.weight (p.1 * p.2) /
    (s.left.weight p.1 * s.right.weight p.2 * 1.019 ^ s.rank)

/-! ## Going through all the shapes -/

instance : DecidablePred Valid := fun _ => inferInstanceAs (Decidable (_ ∧ _))

instance (P : Shape → Prop) [DecidablePred P] : Decidable (∀ s : Shape, s.Valid → P s) :=
  decidable_of_iff (∀ H, 0 ∈ H → ∀ l r, Valid ⟨H, l, r, true⟩ → ∀ top, P ⟨H, l, r, top⟩)
    ⟨fun h s valid => h s.flips valid.1 s.left s.right valid s.top, fun h _ _ _ _ valid _ => h _ valid⟩

theorem weight_mem : ∀ s : Shape, s.Valid → ∀ π, 1 / 8 ≤ s.weight π ∧ s.weight π ≤ 7 / 5 := by decide +kernel

theorem chance_add : ∀ s : Shape, s.Valid → ∀ y i, s.chance y 0 i + s.chance y 1 i = 1 := by decide +kernel

/-- No value is very unlikely, no value of an external argument is very likely, and a fair coin is not compressed. -/
theorem chance_mem : ∀ s : Shape, s.Valid → ∀ y b i, 1 / 16 ≤ s.chance y b i ∧
    s.chance y b i ≤ (if s.source i = .external then 7 / 10 else 1) ∧ (s.fair i → s.chance y b i = 1 / 2) := by
  decide +kernel

/-- A gate gains or loses at most one bit. -/
theorem balance_mem : ∀ s : Shape, s.Valid → ∀ p, 1 / 2 ≤ s.balance p ∧ s.balance p ≤ 2 := by decide +kernel

/-- **The inequalities (9.2).** On average over its flips, a gate makes no loss. -/
theorem one_le_prod_balance : ∀ s : Shape, s.Valid → ∀ p, 1 ≤ ∏ d ∈ s.flips, s.balance (p + d) := by decide +kernel

end Shape

end FiveNGates
