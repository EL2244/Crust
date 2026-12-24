import DecodingToLWE.Preliminaries.Advantage
import DecodingToLWE.Preliminaries.Probability.Independence

/-! # Programs

The reductions are written as randomized straight-line programs on cells. A cell holds a value from a small set, such as a
residue or an index, and larger values are pairs and arrays of cells. Wiring is free. A sample of any distribution that does not
depend on the input costs only its length: this is the paper's random advice (Section 6.1). The other operations come from a set
of primitives.

None of this has to be trusted. The theorems are stated for circuits, and the folder `Attackers` compiles programs to circuits. -/

noncomputable section
namespace DecodingToLWE
open Classical

set_option checkBinderAnnotations false in
/-- How a value is stored: in one cell, as a pair, or as an array. -/
class inductive Layout : Type → Type 1
  | atom (X : Type) : Layout X
  | prod (X Y : Type) [Layout X] [Layout Y] : Layout (X × Y)
  | array (ι X : Type) [Finite ι] [Layout X] : Layout (ι → X)

attribute [instance low] Layout.atom

attribute [instance] Layout.prod Layout.array

instance (m n R : Type) [Finite m] [Finite n] [Layout R] : Layout (Matrix m n R) := .array m (n → R)

/-- The number of cells of a value. -/
def cells : (X : Type) → [Layout X] → ℕ
  | _, .atom _ => 1
  | _, @Layout.prod X Y _ _ => cells X + cells Y
  | _, @Layout.array ι X _ _ => Nat.card ι * cells X

/-- A set of primitive operations with their costs. -/
def Prims := ∀ (X Y : Type) [Layout X] [Layout Y], (X → Law Y) → ℕ → Prop

/-- `Prog B f c` says that a program of cost at most `c` over the primitives `B` computes the randomized map `f`. -/
inductive Prog (B : Prims) : {X Y : Type} → [Layout X] → [Layout Y] → (X → Law Y) → ℕ → Prop
  | prim {X Y} [Layout X] [Layout Y] {f : X → Law Y} {c} : B X Y f c → Prog B f c
  | le {X Y} [Layout X] [Layout Y] {f : X → Law Y} {c d} : Prog B f c → c ≤ d → Prog B f d
  | comp {X Y Z} [Layout X] [Layout Y] [Layout Z] {f : X → Law Y} {g : Y → Law Z} {c d} :
      Prog B f c → Prog B g d → Prog B (fun x => f x >>= g) (c + d)
  | id {X} [Layout X] : Prog B (fun x : X => pure x) 0
  | draw {X Y} [Layout X] [Layout Y] (μ : Law Y) : Prog B (fun _ : X => μ) (cells Y)
  | pair {X Y Z} [Layout X] [Layout Y] [Layout Z] {f : X → Law Y} {g : X → Law Z} {c d} :
      Prog B f c → Prog B g d → Prog B (fun x => do pure (← f x, ← g x)) (c + d)
  | fst {X Y} [Layout X] [Layout Y] : Prog B (fun p : X × Y => pure p.1) 0
  | snd {X Y} [Layout X] [Layout Y] : Prog B (fun p : X × Y => pure p.2) 0
  | array {X ι Y} [Layout X] [Fintype ι] [Layout Y] {f : ι → X → Law Y} {c : ι → ℕ} :
      (∀ i, Prog B (f i) (c i)) → Prog B (fun x => pi fun i => f i x) (∑ i, (c i + 1))
  | get {ι Y} [Finite ι] [Layout Y] (i : ι) : Prog B (fun a : ι → Y => pure (a i)) 0
  | lookup {ι Y} [Finite ι] [Layout Y] :
      Prog B (fun p : (ι → Y) × ι => pure (p.1 p.2)) (cells ι + 1 + Nat.card ι * (cells Y - 1))

variable (B : Prims) {X Y : Type} [Layout X] [Layout Y]

/-- The function `f` is computed at cost `c`. -/
abbrev Fn (f : X → Y) (c : ℕ) := Prog B (fun x => pure (f x)) c

/-- Ring operations and equality tests in `R` have cost one. -/
class Arith (R : Type) [Ring R] [Finite R] : Prop where
  add : Fn B (fun p : R × R => p.1 + p.2) 1
  sub : Fn B (fun p : R × R => p.1 - p.2) 1
  mul : Fn B (fun p : R × R => p.1 * p.2) 1
  eq : Fn B (fun p : R × R => decide (p.1 = p.2)) 1

/-- Every program over `B` is a program over `B'` of the same cost. -/
class Within (B : outParam Prims) (B' : Prims) : Prop where
  lift {X Y : Type} [Layout X] [Layout Y] {f : X → Law Y} {c : ℕ} : Prog B f c → Prog B' f c

end DecodingToLWE
