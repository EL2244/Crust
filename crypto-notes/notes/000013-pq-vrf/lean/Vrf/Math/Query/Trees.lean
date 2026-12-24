import Common.Oracle
import Common.Dist
import LowerBounds.Seeds.Statement.Stock
/-! # Honest parties as query trees, tables and posteriors

The oracle is a uniform function on a finite set of points, and
each point has a finite type of answers of its own, so one call may have any length. An honest algorithm with its coins
fixed is a decision tree (the trees of note 000001). An attacker is a program of `Common.Prog`: it draws, computes
without bound, and its calls are counted by `Prog.Calls`. -/
noncomputable section
namespace Vrf.Bounds
open Classical Common

/-- A deterministic algorithm that asks points `p : P`, gets answers in `Y p` and returns a value of `A`. -/
abbrev Tree (P : Type) (Y : P → Type) (A : Type) : Type := LowerBounds.Seeds.Stock.Tree P Y A
/-- A whole oracle. -/
abbrev Oracle (P : Type) (Y : P → Type) : Type := (p : P) → Y p
/-- A part of an oracle: the points that somebody has asked, with their answers. -/
abbrev Table (P : Type) (Y : P → Type) : Type := (p : P) → Option (Y p)

variable {P A B : Type} {Y : P → Type}

namespace Tree
/-- The value that the algorithm returns under the oracle `H`. -/
def run (H : Oracle P Y) : Tree P Y A → A
  | .leaf a => a
  | .node p k => run H (k (H p))
/-- The points that it asks under `H`, in order and with repeats. -/
def asked (H : Oracle P Y) : Tree P Y A → List P
  | .leaf _ => []
  | .node p k => p :: asked H (k (H p))
/-- The part of `H` that it sees. -/
def seen (H : Oracle P Y) (t : Tree P Y A) : Table P Y := fun p => if p ∈ t.asked H then some (H p) else none
/-- On every path it makes at most `n` calls. -/
def Depth : Tree P Y A → ℕ → Prop
  | .leaf _, _ => True
  | .node _ k, n => 0 < n ∧ ∀ y, Depth (k y) (n - 1)
/-- One algorithm after another. -/
def bind : Tree P Y A → (A → Tree P Y B) → Tree P Y B
  | .leaf a, f => f a
  | .node p k, f => .node p fun y => bind (k y) f
/-- The algorithm as a program that draws nothing. -/
def toProg : Tree P Y A → Prog P Y A
  | .leaf a => .ret a
  | .node p k => .ask p fun y => toProg (k y)
/-- The algorithm with the points of the table `D` answered from it, and only the others asked. -/
def helped (D : Table P Y) : Tree P Y A → Tree P Y A
  | .leaf a => .leaf a
  | .node p k => match D p with
    | some y => helped D (k y)
    | none => .node p fun y => helped D (k y)
end Tree

namespace Table
/-- The oracle agrees with the table. -/
def Fits (D : Table P Y) (H : Oracle P Y) : Prop := ∀ p y, D p = some y → H p = y
/-- The table written over an oracle. -/
def onto (D : Table P Y) (H : Oracle P Y) : Oracle P Y := fun p => (D p).getD (H p)
/-- The entries of `D`, and those of `D'` at the other points. -/
def union (D D' : Table P Y) : Table P Y := fun p => (D p).orElse fun _ => D' p
/-- The table has an entry at the point. -/
def Has (D : Table P Y) (p : P) : Prop := (D p).isSome
end Table

/-- The random oracle, drawn whole. -/
def oracle (P : Type) (Y : P → Type) [Fintype P] [∀ p, Fintype (Y p)] [∀ p, Nonempty (Y p)] : PMF (Oracle P Y) :=
  unif (Oracle P Y)

/-- The chance of an event. -/
def chance {Ω : Type} (μ : PMF Ω) (E : Ω → Prop) : ℝ := (μ.toOuterMeasure {ω | E ω}).toReal
/-- The mean of a real quantity over a distribution on a finite type. -/
def avg {Ω : Type} [Fintype Ω] (μ : PMF Ω) (f : Ω → ℝ) : ℝ := ∑ ω, (μ ω).toReal * f ω
/-- The entropy in bits of `X`, over a distribution on a finite type. -/
def bits {Ω α : Type} [Fintype Ω] (μ : PMF Ω) (X : Ω → α) : ℝ :=
  LowerBounds.Entropy.H (fun ω => (μ ω).toReal) X / Real.log 2
/-- The entropy in bits of `X` given `Z`. -/
def bitsGiven {Ω α β : Type} [Fintype Ω] (μ : PMF Ω) (X : Ω → α) (Z : Ω → β) : ℝ :=
  LowerBounds.Entropy.Hc (fun ω => (μ ω).toReal) X Z / Real.log 2

/-- The calls that a program makes when the world's functions `g` answer them, each with its answer, in order. -/
def logged {Q α : Type} {R : Q → Type} (g : (x : Q) → R x) : Prog Q R α → PMF (α × List (Σ x, R x))
  | .ret a => .pure (a, [])
  | .draw p k => p.bind fun b => logged g (k b)
  | .ask x k => (logged g (k (g x))).map fun r => (r.1, ⟨x, g x⟩ :: r.2)
/-- **The posterior.** The world `ω` is drawn from `μ` and answers a call `x` by `ans ω x`. This is its
distribution given that it gave the answers of the view `V`. -/
def posterior {Ω Q : Type} {R : Q → Type} (μ : PMF Ω) (ans : Ω → (x : Q) → R x) (V : List (Σ x, R x)) : PMF Ω :=
  given μ fun ω => ∀ e ∈ V, ans ω e.1 = e.2

end Vrf.Bounds
