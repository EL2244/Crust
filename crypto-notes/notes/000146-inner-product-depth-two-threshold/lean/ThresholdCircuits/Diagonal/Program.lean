import ThresholdCircuits.Formulas.Defs
import ThresholdCircuits.Definitions

/-!
# Programs

These programs take the place of the paper's Turing machine. A program is a sum of products of many *calls* to a few
*routines*. A routine is a sum of formulas, its *variants*. The description of a program is short, because each routine
is written down only once. The time is the total degree of the variants that occur in one term.

A routine refers to its arguments by names, and each call says what the names stand for.
-/

noncomputable section

namespace ThresholdCircuits

/-- The bits that a routine can read: the input of a named vertex, the common input, a named constant, and a named block
of the work memory. -/
abbrev Argument (Name Own Common Offset : Type) : Type := Name × Own ⊕ Common ⊕ Name ⊕ Name × Offset

/-- A program whose input has the bits `Own` at each vertex of `V`, and the further bits `Common`. -/
structure Program (V Own Common : Type) where
  (Branch Call Routine Name Block Offset : Type)
  Variant : Routine → Type
  [branchFintype : Fintype Branch] [callFintype : Fintype Call] [callDecidableEq : DecidableEq Call]
  [routineFintype : Fintype Routine] [nameFintype : Fintype Name] [blockFintype : Fintype Block]
  [offsetFintype : Fintype Offset] [variantFintype : ∀ r, Fintype (Variant r)]
  routine : Branch → Call → Routine
  vertex : Branch → Call → Name → V
  constant : Branch → Call → Name → Bool
  block : Branch → Call → Name → Block
  body : ∀ r, Variant r → (Argument Name Own Common Offset → Bool) → ℤ
  degree : ∀ r, Variant r → ℕ

namespace Program

attribute [instance] branchFintype callFintype callDecidableEq routineFintype nameFintype blockFintype offsetFintype
  variantFintype

variable {V Own Common : Type} (P : Program V Own Common) (ξ : V → Own → Bool) (X : Common → Bool)

/-- What the call `c` in the branch `b` sees, when the work memory holds `z`. -/
def arguments (z : P.Block × P.Offset → Bool) (b : P.Branch) (c : P.Call) : Argument P.Name Own Common P.Offset → Bool
  | .inl (name, i) => ξ (P.vertex b c name) i
  | .inr (.inl j) => X j
  | .inr (.inr (.inl name)) => P.constant b c name
  | .inr (.inr (.inr (name, offset))) => z (P.block b c name, offset)

/-- The term for one branch and one variant in each call. The work memory is uniformly random. -/
def term (b : P.Branch) (variant : ∀ c, P.Variant (P.routine b c)) : ℝ :=
  (unif (P.Block × P.Offset → Bool)).ex fun z => ∏ c, (P.body _ (variant c) (P.arguments ξ X z b c) : ℝ)

/-- The value of the program. -/
def value : ℝ := ∑ b, ∑ variant, P.term ξ X b variant

/-- The terms of total degree above `M` vanish. -/
def RunsIn (M : ℕ) : Prop :=
  ∀ ξ X b (variant : ∀ c, P.Variant (P.routine b c)), M < ∑ c, P.degree _ (variant c) → P.term ξ X b variant = 0

/-- Everything about the program, except for the numbers of calls and blocks, is at most `S`. -/
structure Small (S : ℕ) : Prop where
  branch : Fintype.card P.Branch ≤ S
  routine : Fintype.card P.Routine ≤ S
  variant : ∀ r, Fintype.card (P.Variant r) ≤ S
  name : Fintype.card P.Name ≤ S
  offset : Fintype.card P.Offset ≤ S
  degree : ∀ r v, P.degree r v ≤ S
  cheap : ∀ r v, Cheap (fun x i => Bool.toNat (x i)) S (P.degree r v) (P.body r v)

/-- The number of words needed to write down the calls. -/
def length : ℕ :=
  (Fintype.card P.Branch * Fintype.card P.Call + 1) *
    (Fintype.card P.Name + Fintype.card P.Routine + Fintype.card P.Branch + 1) + Fintype.card P.Block

end Program

end ThresholdCircuits
