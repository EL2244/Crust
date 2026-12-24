import Toolkit.Definitions.Problems
/-!
# Programs and their steps

The reductions are straight-line programs. Only pairing, constants and memory accesses are built in. Everything else
comes from a list `B` of operations with their costs. Each theorem holds for every `B` that has the operations named in
its hypotheses. `Statements/ModelTests.lean` compares this model with Boolean circuits and with the word RAM.
-/
namespace Toolkit
noncomputable section
open scoped Classical

set_option checkBinderAnnotations false in
/-- How a value is stored: one cell, a pair, or an array. Any type that is not visibly a pair, a function on a finite
type or a matrix is one cell, which a program can inspect only by an operation or by using it as an index. -/
class inductive Layout : Type → Type 1
  | atom (X : Type) : Layout X
  | prod (X Y : Type) [Layout X] [Layout Y] : Layout (X × Y)
  | array (ι X : Type) [Finite ι] [Layout X] : Layout (ι → X)

attribute [instance low] Layout.atom
attribute [instance] Layout.prod Layout.array
instance (m n R : Type) [Finite m] [Finite n] [Layout R] : Layout (Matrix m n R) := .array m (n → R)

/-- The number of cells. -/
def cells : (X : Type) → [Layout X] → ℕ
  | _, .atom _ => 1
  | _, @Layout.prod X Y _ _ => cells X + cells Y
  | _, @Layout.array ι X _ _ => Nat.card ι * cells X

/-- A list of operations: which randomized maps are available, and at what cost. -/
def Operations := ∀ (X Y : Type) [Layout X] [Layout Y], (X → Law Y) → ℕ → Prop

/-- `Program B f c`: the randomized map `f` is a straight-line program of at most `c` steps over the operations `B`. -/
inductive Program (B : Operations) : {X Y : Type} → [Layout X] → [Layout Y] → (X → Law Y) → ℕ → Prop
  | prim {X Y} [Layout X] [Layout Y] {f : X → Law Y} {c} : B X Y f c → Program B f c
  | le {X Y} [Layout X] [Layout Y] {f : X → Law Y} {c d} : Program B f c → c ≤ d → Program B f d
  | comp {X Y Z} [Layout X] [Layout Y] [Layout Z] {f : X → Law Y} {g : Y → Law Z} {c d} :
      Program B f c → Program B g d → Program B (fun x => f x >>= g) (c + d)
  | id {X} [Layout X] : Program B (fun x : X => pure x) 0
  /-- A constant or a table. Each cell costs one step, and the work of finding it is not counted. -/
  | const {X Y} [Layout X] [Layout Y] (y : Y) : Program B (fun _ : X => pure y) (cells Y)
  | pair {X Y Z} [Layout X] [Layout Y] [Layout Z] {f : X → Law Y} {g : X → Law Z} {c d} :
      Program B f c → Program B g d → Program B (fun x => do pure (← f x, ← g x)) (c + d)
  | fst {X Y} [Layout X] [Layout Y] : Program B (fun p : X × Y => pure p.1) 0
  | snd {X Y} [Layout X] [Layout Y] : Program B (fun p : X × Y => pure p.2) 0
  /-- Fill an array. Each entry takes one program, with fresh coins, and one write. -/
  | array {X ι Y} [Layout X] [Fintype ι] [Layout Y] {f : ι → X → Law Y} {c : ι → ℕ} :
      (∀ i, Program B (f i) (c i)) → Program B (fun x => Law.pi fun i => f i x) (∑ i, (c i + 1))
  /-- Read at a fixed index. -/
  | get {ι Y} [Finite ι] [Layout Y] (i : ι) : Program B (fun a : ι → Y => pure (a i)) 0
  /-- Read at a computed index, which is one cell. An entry of one cell is a memory access. A wider entry is selected cell
  by cell from the whole array. A branch is a read of an array over `Bool`, so both sides count. -/
  | lookup {ι Y} [Finite ι] [Layout Y] :
      Program B (fun p : (ι → Y) × ι => pure (p.1 p.2)) (2 + Nat.card ι * (cells Y - 1))

variable (B : Operations) {X Y : Type} [Layout X] [Layout Y]

/-- The function `f` is computed at cost `c`. -/
abbrev Computes (f : X → Y) (c : ℕ) := Program B (fun x => pure (f x)) c

/-- The distribution `μ` is sampled exactly, at cost `c`. -/
abbrev Draws (μ : Law Y) (c : ℕ) := Program B (fun _ : Unit => μ) c

/-- An addition, subtraction, multiplication, comparison or uniform draw in the ring `R` is one step. -/
class Arith (R : Type) [Ring R] [Finite R] : Prop where
  add : Computes B (fun p : R × R => p.1 + p.2) 1
  sub : Computes B (fun p : R × R => p.1 - p.2) 1
  mul : Computes B (fun p : R × R => p.1 * p.2) 1
  eq : Computes B (fun p : R × R => decide (p.1 = p.2)) 1
  draw : Draws B (unif R) 1

/-- An inversion in `R` costs `c`. It returns `0` on a non-unit. -/
abbrev Inverts (R : Type) [Ring R] (c : ℕ) := Computes B (Ring.inverse : R → R) c

/-- Extracting one digit of a residue modulo `q`, in base `β`, costs `c`. -/
abbrev ExtractsDigits (q β c : ℕ) := ∀ i : ℕ, Computes B (fun x : ZMod q => ((x.val / β ^ i % β : ℕ) : ZMod q)) c

/-- No solver of cost at most `T` has advantage above `ε`; `adv` is `P.adv` for a decision or search problem. A quantum
solver is covered by listing it among the operations, with its cost. -/
def Hard (adv : (X → Law Y) → ℝ) (T : ℕ) (ε : ℝ) : Prop := ∀ D, Program B D T → adv D ≤ ε

end
end Toolkit
