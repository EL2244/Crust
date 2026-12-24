import AnyHardCode.Codes.Masks
import Shared.Algebra.Groups.Alternating

/-! # Layouts (Definition 12.4)

A layout is the parties' guess at where a false symmetry lies. It names a few anchors, and cells of options, and it leaves
a set of columns free to follow them.

It differs from the paper's in three ways. It has thirteen anchors rather than eight, which shortens the derivation. It picks
one point in every column, so that anchors and options are just columns. And it has no set `P`, because our test for the
last line (in `Layouts.Test`) does not need one; the whole set `Z` is free. -/

noncomputable section
namespace AnyHardCode
open Finset

/-- A layout with `y` cells, for codes of length `n`. -/
@[ext] structure Layout (F : Type) [Field F] (n y : ℕ) : Type where
  /-- Picks one point in each column. -/
  scalar : Fin n → Fˣ
  anchor : Fin 13 → Fin n
  /-- The options of each cell. -/
  cell : Fin y → Finset (Fin n)
  /-- The paper's `Z`. Every claim allows an arbitrary mask on these columns. -/
  free : Finset (Fin n)

namespace Layout
variable {F : Type} [Field F] {n y : ℕ} (L : Layout F n y)

/-- The point that the layout picks in column `i`. -/
def point (i : Fin n) : Point F n := (i, L.scalar i)

/-- The mask that permutes these points by `σ`. -/
def lift : Equiv.Perm (Fin n) →* Mask F n :=
  .mk' (fun σ => ⟨σ, fun i => L.scalar (σ i) * (L.scalar i)⁻¹⟩) fun _ _ => Mask.ext rfl (funext fun _ => by simp [mul_assoc])

/-- The mask `(a b c)`, which sends the point of `a` to that of `b`, and so on. -/
def cycle (a b c : Fin n) : Mask F n := L.lift (Equiv.Perm.threeCycle a b c)

/-- The paper's `τ`, the cycle of the first three anchors. -/
def target : Mask F n := L.cycle (L.anchor 0) (L.anchor 1) (L.anchor 2)

/-- The paper's `W`: the anchors and the options. -/
def named : Finset (Fin n) := univ.image L.anchor ∪ univ.biUnion L.cell

/-- The paper's `Q`: the columns that are neither named nor free. -/
def rest : Finset (Fin n) := (L.named ∪ L.free)ᶜ

/-- The parts of the layout are disjoint and do not cover all columns, and each cell has at most `cap` options. -/
@[mk_iff] structure Valid (cap : ℕ) : Prop where
  anchor_injective : Function.Injective L.anchor
  anchor_notMem_free : ∀ k, L.anchor k ∉ L.free
  anchor_notMem_cell : ∀ k j, L.anchor k ∉ L.cell j
  cell_disjoint_free : ∀ j, Disjoint (L.cell j) L.free
  cell_disjoint : ∀ j j', j ≠ j' → Disjoint (L.cell j) (L.cell j')
  card_cell : ∀ j, #(L.cell j) ≤ cap
  rest_nonempty : L.rest.Nonempty

@[simp] theorem point_fst (i : Fin n) : (L.point i).1 = i := rfl

theorem point_injective : Function.Injective L.point := fun _ _ h => congrArg Prod.fst h

@[simp] theorem lift_perm (σ : Equiv.Perm (Fin n)) : (L.lift σ).perm = σ := rfl

@[simp] theorem lift_smul_point (σ : Equiv.Perm (Fin n)) (i : Fin n) : L.lift σ • L.point i = L.point (σ i) :=
  Prod.ext rfl (inv_mul_cancel_right _ _)

theorem mem_named {i : Fin n} : i ∈ L.named ↔ (∃ k, L.anchor k = i) ∨ ∃ j, i ∈ L.cell j := by simp [named]

theorem mem_rest {i : Fin n} : i ∈ L.rest ↔ i ∉ L.named ∧ i ∉ L.free := by simp [rest]

end Layout
end AnyHardCode
