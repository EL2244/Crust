import Mathlib
import Shared.ProofSystems.Derivation
import LovaszSchrijver.Definitions.Formula

/-!
# Nodes (Section 3.3)

The assignments of the lifted formula form a matrix, whose row lists the pointers and whose column lists the tables.
A linear line of a proof, like a gate of a circuit, compares a function of the row with a function of the column. We call
such a comparison a node. Both lower bounds come from one theorem about sequences of nodes, in `NodeTheorem`.
-/

noncomputable section

namespace LSLowerBound

/-- A pointer for each edge. -/
abbrev Row (E : Type) (t : ℕ) := E → Address t × Bool

/-- A table for each edge. -/
abbrev Column (E : Type) (t : ℕ) := E → Address t → Bool

/-- The hidden bits `z(x, y)`. -/
def hidden {E : Type} {t : ℕ} (x : Row E t) (y : Column E t) : E → Bool := fun e => (x e).2 ^^ y e (x e).1

/-- The hidden bits violate the vertex `u`. -/
def Violates {V E : Type} [Fintype E] (G : Multigraph V E) (charge : V → ZMod 2) {t : ℕ} (u : V) (x : Row E t)
    (y : Column E t) : Prop :=
  ¬ProofSystems.Tseitin.HoldsAt G charge u (hidden x y)

/-- The assertion `a x ≤ b y`. -/
structure Node (X Y : Type) where
  a : X → ℝ
  b : Y → ℝ

variable {V X Y : Type}

def Node.slack (g : Node X Y) (x : X) (y : Y) : ℝ := g.b y - g.a x

/-- The pair lies in the triangle of `g`. -/
def Node.Fails (g : Node X Y) (x : X) (y : Y) : Prop := g.b y < g.a x

/-- The node whose slack is 1. It stands for a factor that is absent. -/
def Node.one : Node X Y := ⟨fun _ => 0, fun _ => 1⟩

instance : Inhabited (Node X Y) := ⟨.one⟩

/-- A node can be changed outside a rectangle so that it never fails there: make `a` very small, or `b` very large. -/
theorem Node.exists_restriction [Finite X] [Finite Y] (g : Node X Y) (A : X → Prop) (B : Y → Prop) :
    ∃ g' : Node X Y, (∀ x y, A x → B y → g'.a x = g.a x ∧ g'.b y = g.b y) ∧ ∀ x y, g'.Fails x y → A x ∧ B y := by
  classical
  obtain ⟨top, le_top⟩ := Finite.exists_le g.a
  obtain ⟨bottom, bottom_le⟩ := Finite.exists_ge fun y => if B y then g.b y else top
  refine ⟨⟨fun x => if A x then g.a x else bottom, fun y => if B y then g.b y else top⟩,
    fun x y hx hy => ⟨ite_eq_left hx, ite_eq_left hy⟩, fun x y fails => ?_⟩
  have := le_top x
  have := bottom_le y
  simp only [Node.Fails] at fails
  grind

/-- A product of a nonnegative function of the row, one of the column, two slacks and a square. -/
structure Summand (X Y : Type) where
  α : X → ℝ
  β : Y → ℝ
  α_nonneg : ∀ x, 0 ≤ α x
  β_nonneg : ∀ y, 0 ≤ β y
  (left right squared : Node X Y)

def Summand.value (j : Summand X Y) (x : X) (y : Y) : ℝ :=
  j.α x * j.β y * j.left.slack x y * j.right.slack x y * j.squared.slack x y ^ 2

/-- The slack of a node is a summand. -/
def Summand.ofNode (g : Node X Y) : Summand X Y := ⟨1, 1, fun _ => zero_le_one, fun _ => zero_le_one, g, .one, .one⟩

theorem Summand.value_ofNode (g : Node X Y) : (Summand.ofNode g).value = g.slack := by
  funext x y
  simp [ofNode, value, Node.slack, Node.one]

/-- The three kinds of nodes (Definitions 3.3 and 3.4). -/
inductive Node.Infers (violates : V → X → Y → Prop) (m : ℕ) (premises : List (Node X Y)) (g : Node X Y) : Prop
  /-- A leaf fails only where one fixed vertex is violated. -/
  | leaf (u : V) : (∀ x y, g.Fails x y → violates u x y) → Node.Infers violates m premises g
  /-- A union node fails only where one of two premises fails. -/
  | union {p q : Node X Y} : p ∈ premises → q ∈ premises → (∀ x y, g.Fails x y → p.Fails x y ∨ q.Fails x y) →
      Node.Infers violates m premises g
  /-- Where a conical node fails, its slack is a sum of at most `m` products that would be nonnegative if the premises
  held. -/
  | conical (summands : List (Summand X Y)) : summands.length ≤ m →
      (∀ j ∈ summands, j.left ∈ Node.one :: premises ∧ j.right ∈ Node.one :: premises) →
      (∀ x y, g.Fails x y → g.slack x y = (summands.map (·.value x y)).sum) → Node.Infers violates m premises g

end LSLowerBound
