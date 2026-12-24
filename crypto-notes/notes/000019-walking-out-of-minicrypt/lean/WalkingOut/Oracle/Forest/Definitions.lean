import WalkingOut.Oracle.Tools.Resampling
import WalkingOut.Oracle.Tools.Queries

/-!
# Random forests (Section 10.3)

A string of the walk, together with its clock, is the *label* of a node in a random forest. A *cell* is a label together
with a letter, which says "mask" or "move" and gives the coins. The oracle assigns to each cell the label of a child and
a correctness bit.

The model differs from the paper's in four ways, none of which is visible in the theorem.

* Before the last clock, every label has a child for every letter, whether or not it can be reached from a root. So no
  answer is ⊥, and the cells of a configuration are independent. A label that no root leads to is dead.
* An incorrect move always leads to a dead node. In the paper, height 0 is an exception.
* Heights are measured in bits: height `t` in the paper is `α t` here. A letter that lowers the height by `d` bits is
  correct with probability `2^(-d)`.
* A label that several nodes share has the least of their heights, so we speak of "height at most `t`".

The sets of cells and labels are left abstract. The same lemmas then serve for the forest of one length, which the walk
uses, and for the union of all the forests that a protocol can reach.
-/

noncomputable section
namespace WalkingOut.Oracle
open scoped Finset

/-- A random forest before its values are drawn. -/
structure Forest : Type 1 where
  Cell : Type
  Label : Type
  /-- The random value of a cell is uniform in this set. -/
  Value : Cell → Type
  [cells : Fintype Cell]
  [labels : Fintype Label]
  [sameCell : DecidableEq Cell]
  [sameLabel : DecidableEq Label]
  [finiteValues : ∀ c, Finite (Value c)]
  [someValue : ∀ c, Nonempty (Value c)]
  /-- The label from which a cell leads. -/
  parent : Cell → Label
  /-- The child that a value names. -/
  childOf : ∀ c, Value c → Label
  /-- Whether a value stands for a correct letter. -/
  Correct : ∀ c, Value c → Prop
  /-- The number of bits by which a correct letter lowers the height: 0 for a mask and `α` for a move. -/
  drop : Cell → ℕ
  /-- The label is a root of the given height. -/
  root : Label → ℕ → Prop
  clock : Label → ℕ
  /-- The label lies in the random part of the forest. The rest is small, and Eve is given it as advice. -/
  Unfixed : Label → Prop
  /-- The last clock. -/
  T : ℕ
  clock_le : ∀ h, clock h ≤ T
  clock_childOf : ∀ c v, clock (childOf c v) = clock (parent c) + 1
  not_root_childOf : ∀ c v t, ¬root (childOf c v) t
  unfixed_childOf : ∀ c v, Unfixed (childOf c v) ↔ Unfixed (parent c)
  pr_correct_le : ∀ c, (unif (Value c)).pr (Correct c) ≤ 1 / 2 ^ drop c

namespace Forest
attribute [instance] cells labels sameCell sameLabel finiteValues someValue
variable (W : Forest)

/-! ## Configurations and heights -/

/-- A configuration has two independent values for each cell `c`. The value at the *place* `(c, false)` names the child,
and the value at the place `(c, true)` decides whether the letter is correct. -/
abbrev Config : Type := ∀ j : W.Cell × Bool, W.Value j.1

/-- A fixed configuration, which fills the places that do not matter. -/
def blank : W.Config := Classical.arbitrary _

variable {W}

/-- The label to which the cell `c` leads. -/
def child (x : W.Config) (c : W.Cell) : W.Label := W.childOf c (x (c, false))

/-- The correctness bit of the cell `c`. -/
def IsCorrect (x : W.Config) (c : W.Cell) : Prop := W.Correct c (x (c, true))

/-- The label `h` has height at most `t`, if the labels `Λ` start at their given heights and only the cells `K` are
used. -/
inductive HeightVia (Λ : W.Label → ℕ → Prop) (K : W.Cell → Prop) (x : W.Config) : W.Label → ℕ → Prop
  | base {h s t} : Λ h s → s ≤ t → HeightVia Λ K x h t
  | step {c t} : K c → HeightVia Λ K x (W.parent c) (t + W.drop c) → IsCorrect x c → HeightVia Λ K x (child x c) t

/-- The label `h` has height at most `t`: a path of correct letters leads down to it from a root. -/
abbrev HeightLe (x : W.Config) : W.Label → ℕ → Prop := HeightVia W.root (fun _ => True) x

/-- A path of correct letters through the cells `R` leads to `h`, and would take a string from height `a` to height at
most `t`. It may start at any label. -/
abbrev FallsFrom (a : ℕ) (R : W.Cell → Prop) (x : W.Config) : W.Label → ℕ → Prop := HeightVia (fun _ s => s = a) R x

/-- Some path leads to the label from a root or from a label in `S`. -/
inductive Reach (S : Finset W.Label) (x : W.Config) : W.Label → Prop
  | root {h t} : W.root h t → Reach S x h
  | base {h} : h ∈ S → Reach S x h
  | step {c} : Reach S x (W.parent c) → Reach S x (child x c)

/-- The nodes of the random part of the forest have distinct labels. -/
def CollisionFree (x : W.Config) : Prop :=
  ∀ c c', W.Unfixed (W.parent c) → Reach ∅ x (W.parent c) → Reach ∅ x (W.parent c') → child x c = child x c' → c = c'

/-! ## Composite queries -/

variable (W) in
/-- `Child(c)` for a cell `c`, or `Height(h, θ)` for a label `h` and a cut-off `θ`. -/
abbrev Query : Type := W.Cell ⊕ W.Label × ℕ

variable (W) in
/-- A label, and a set of upper bounds on its height. -/
abbrev Answer : Type := W.Label × (ℕ → Prop)

/-- The label about which a query asks. -/
def subject : W.Query → W.Label := Sum.elim W.parent Prod.fst

/-- The answers when heights are given by `L`. A Height query reveals only the bounds up to its cut-off. -/
def answerWith (L : W.Label → ℕ → Prop) (x : W.Config) : W.Query → W.Answer
  | .inl c => (child x c, fun _ => False)
  | .inr (h, θ) => (h, fun t => t ≤ θ ∧ L h t)

/-- The answers of the configuration `x`. -/
def answer (x : W.Config) : W.Query → W.Answer := answerWith (HeightLe x) x

/-- The query has cut-off at most `θ`. -/
def CutOff (θ : ℕ) : W.Query → Prop
  | .inl _ => True
  | .inr (_, t) => t ≤ θ

theorem CutOff.mono {θ θ' : ℕ} : ∀ {q : W.Query}, CutOff θ q → θ ≤ θ' → CutOff θ' q
  | .inl _, _, _ => trivial
  | .inr _, h, le => le_trans h le

/-! ## Fixed cells, and long labels -/

/-- The cells whose values are given: those in `U`, and all outside the random part. -/
def Fixed (U : Finset W.Cell) (c : W.Cell) : Prop := c ∈ U ∨ ¬W.Unfixed (W.parent c)

/-- The configuration that is `x` on the fixed cells and `y` elsewhere. For a uniform `y` it is almost a sample from the
paper's `P_ρ` (`Restriction.close_law`). -/
def patch (U : Finset W.Cell) (x y : W.Config) : W.Config := mix (fun j => Fixed U j.1) x y

open scoped Classical in
variable (W) in
/-- There are far fewer nodes than labels, even with `B` more starting points. Each cell has a weight, which is
`2^(-s/2)` if its child has `s` random bits, and the reachable cells have total weight at most `σ`. Then some node has a
given label with probability at most `σ`, and some two nodes collide with probability at most `σ²`. -/
structure Sparse (B : ℕ) (σ : ℝ) : Type where
  weight : W.Cell → ℝ
  weight_nonneg : ∀ c, 0 ≤ weight c
  pr_hit : ∀ c h, ((unif (W.Value c)).pr fun v => W.childOf c v = h) ≤ weight c
  pr_collide : ∀ c c' v', ((unif (W.Value c)).pr fun v => W.childOf c v = W.childOf c' v') ≤ weight c * weight c'
  total : ∀ (x : W.Config) (S : Finset W.Label), #S ≤ B →
    ∑ c with W.Unfixed (W.parent c) ∧ Reach S x (W.parent c), weight c ≤ σ

end Forest
end WalkingOut.Oracle
