import SizeDepth.Formula.Expr
import Shared.Complexity.PolyTime.Facts

/-!
# Uniform families of formulas

A family of formulas is uniform if every node has a short name, from which one can quickly find what the node does and
what its children are called.

The members of a family are indexed by some `ω : Ω`, which may include a long input. The *short data* `e ω` are the part of `ω`
that selects the formula. They are a handful of numbers, such as the length of the input and the time bound in binary. "Short"
and "quickly" mean polynomial in the size of the short data, so a node is found in polylogarithmic time.

We use the library's calculus of polynomial time:
* `PTime e f`: the value `f ω` is computed from `e ω` in polynomial time, with numbers in unary. `BTime` says the same of a
  number in binary, `PDec` of a predicate, and `PTree` of a raw code. `Bounded e β`: all elements of `β ω` have short codes.
* `ext e β` adds a variable of type `β` to the short data, and `sub e c` keeps only the indices that satisfy `c`.
* `h.pull φ` carries a fact `h` over to other indices, along a map `φ` under which the short data can be computed.
-/

noncomputable section

namespace SizeDepth

open Complexity

/-- What a node does, if it is not a variable. -/
inductive Op (ν : Type)
  | const (b : Bool) | guess (n : ν) (j : ℕ) | add | mul | sum (n : ν) (k : ℕ)

namespace Op

variable {ν : Type}

/-- An operation is written as a tag, a name and a number in binary. -/
def parts : Op ν → Fin 6 × Option ν × Binary ℕ
  | const false => (0, none, ⟨0⟩)
  | const true => (1, none, ⟨0⟩)
  | guess n j => (2, some n, ⟨j⟩)
  | add => (3, none, ⟨0⟩)
  | mul => (4, none, ⟨0⟩)
  | sum n k => (5, some n, ⟨k⟩)

instance [Coded ν] : Coded (Op ν) := .comap parts <| by
  rintro ((_ | _) | _ | _ | _ | _) ((_ | _) | _ | _ | _ | _) <;> simp [parts]

end Op

instance : Coded Guess := .ofFinite _

namespace Expr

variable {ν ι : Type}

/-- The label of the root. -/
def label : Expr ν ι → ι ⊕ Op ν
  | var i => .inl i
  | const b => .inr (.const b)
  | guess n j => .inr (.guess n j)
  | add _ _ => .inr .add
  | mul _ _ => .inr .mul
  | sum n k _ => .inr (.sum n k)

/-- The left (`false`) or right (`true`) child. A large sum has one child, and by convention a leaf is its own child. -/
def child : Expr ν ι → Bool → Expr ν ι
  | add a b, side | mul a b, side => if side then b else a
  | sum _ _ a, _ => a
  | leaf, _ => leaf

end Expr

variable {Ω ν : Type} [Coded ν] {ι : Ω → Type} [∀ ω, Coded (ι ω)]

/-- A descriptor of the formulas `F ω`. -/
structure Descriptor (e : Ω → Tree) (F : ∀ ω, Expr ν (ι ω)) where
  /-- The names of the nodes. -/
  Node : Ω → Type
  [coded : ∀ ω, Coded (Node ω)]
  /-- The subformula below a node. -/
  expr : ∀ ω, Node ω → Expr ν (ι ω)
  root : ∀ ω, Node ω
  child : ∀ ω, Node ω → Bool → Node ω
  expr_root : ∀ ω, expr ω (root ω) = F ω
  expr_child : ∀ ω n side, expr ω (child ω n side) = (expr ω n).child side
  short : Bounded e Node
  ptime_root : PTime e root
  ptime_child : ∀ side, PTime (ext e Node) fun p => child p.1 p.2 side
  ptime_label : PTime (ext e Node) fun p => (expr p.1 p.2).label

attribute [instance] Descriptor.coded

/-- The formulas `F ω` have a descriptor that works in time polynomial in the size of `e ω`. -/
def Uniform (e : Ω → Tree) (F : ∀ ω, Expr ν (ι ω)) : Prop := Nonempty (Descriptor e F)

/-- The statement `P ω` about a long input `x ω` is decided by uniform formulas, in which every path passes `O(d ω)` nodes
and sums over `O(g ω)` bits. With `ν = Empty` these are ordinary formulas of depth `O(d ω)`. -/
def Definable {ι : Type} [Coded ι] (e : Ω → Tree) (P : Ω → Prop) (ν : Type) [Coded ν] [DecidableEq ν]
    (x : Ω → ι → Bool) (d g : Ω → ℕ) : Prop :=
  ∃ (F : Ω → Expr ν ι) (c : ℕ), Uniform e F ∧ (∀ ω, (F ω).Decides (x ω) (P ω)) ∧
    ∀ ω s, (F ω).cost s ≤ c * (s * (d ω + 1) + g ω)

/-- A string as the input of a formula. It is continued by zeros. -/
def bitAt (x : List Bool) (i : Binary ℕ) : Bool := x.getD i.val false

end SizeDepth
