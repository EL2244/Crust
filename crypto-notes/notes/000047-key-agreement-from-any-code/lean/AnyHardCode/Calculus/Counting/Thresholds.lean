import AnyHardCode.Calculus.Counting.Extension
import AnyHardCode.Calculus.Counting.Moments
import AnyHardCode.Calculus.Needed

/-! # Threshold formulas

`H.atLeast j Z Ψ` says that at least `j` of the lines `Z p` are true, or else the alternative `Ψ` is. This is Section 9 of
the note `key-agreement-from-symmetric-actions`. -/

noncomputable section
namespace AnyHardCode
open Complexity Moments

/-- A finite set of holes, each labeled by a different element of a field that extends `F`. -/
structure Holes (F P : Type) [Field F] [Fintype F] [Coded F] [Fintype P] [Coded P] : Type 1 where
  E : Extension F
  label : P → E.K
  injective : Function.Injective label

namespace Holes

section
variable {α : Type} {α' : Type} {e : α → Tree} {e' : α' → Tree} {F P : α → Type} [∀ a, Field (F a)] [∀ a, Fintype (F a)]
  [∀ a, Coded (F a)] [∀ a, Fintype (P a)] [∀ a, Coded (P a)] {H : ∀ a, Holes (F a) (P a)}

/-- The field and the labels are computed in polynomial time. -/
structure Efficient (e : α → Tree) (H : ∀ a, Holes (F a) (P a)) : Prop where
  field : Extension.Efficient e fun a => (H a).E
  labels : PTime e fun a => (H a).label

attribute [ptime] Efficient.field Efficient.labels

theorem Efficient.pull (h : Efficient e H) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Efficient e' fun a => H (φ a) :=
  ⟨h.field.pull φ hφ, h.labels.pull φ hφ⟩

end

variable {F P : Type} [Field F] [Fintype F] [Coded F] [Fintype P] [Coded P]

/-- The gate for the threshold `j`. -/
@[efficient] def threshold (H : Holes F P) (j : ℕ) : Gate F ((P ⊕ Fin j) × Fin H.E.dim) :=
  H.E.equations (fun s c (m : Fin j) => corrected H.label c m.1 - if m.1 + 1 = j then s else 0) fun _ _ _ _ _ _ => by
    simp only [corrected_linear]
    split_ifs <;> ring

theorem shares_threshold {H : Holes F P} {j : ℕ} {s : F} {c} :
    (H.threshold j).Shares s c ↔ Counts H.label (algebraMap F H.E.K s) (H.E.shares c) := by
  simp only [threshold, Extension.shares_equations, sub_eq_zero, Counts, Fin.forall_iff]

/-- At least `j` of the lines `Z p` are true, or else `Ψ` is. -/
@[efficient] def atLeast (H : Holes F P) (j : ℕ) (Z : P → Line F) (Ψ : Line F) : Line F :=
  H.E.line (H.threshold j) (Sum.elim Z fun _ => Ψ)

variable {Z Z' Z'' : P → Line F} {Γ Ψ Ψ' : Line F} {i j : ℕ}

/-- Derivations inside a threshold formula. -/
@[efficient] def inside (H : Holes F P) (j : ℕ) (d : ∀ p, Z p ⊢ Z' p) (d' : Ψ ⊢ Ψ') : H.atLeast j Z Ψ ⊢ H.atLeast j Z' Ψ' :=
  inGate (H.threshold j) fun k =>
    Derivation.onSum (A := Sum.elim Z fun _ : Fin j => Ψ) (B := Sum.elim Z' fun _ => Ψ') d (fun _ => d') k.1

/-- They may use a line that is known outside it. -/
@[efficient] def usingInside (H : Holes F P) (j : ℕ) (d : ∀ p, Γ ⋏ Z p ⊢ Z' p) (d' : Γ ⋏ Ψ ⊢ Ψ') :
    Γ ⋏ H.atLeast j Z Ψ ⊢ H.atLeast j Z' Ψ' :=
  usingIn (H.threshold j) fun k =>
    Derivation.onSum (A := fun k => Γ ⋏ Sum.elim Z (fun _ : Fin j => Ψ) k) (B := Sum.elim Z' fun _ => Ψ') d (fun _ => d') k.1

/-- The same rule, for use inside `derive`. -/
def _root_.AnyHardCode.Known.inside {H : Holes F P} (h : Known (H.atLeast j Z Ψ)) (f : ∀ p, Known (Z p) → Known (Z' p))
    (g : Known Ψ → Known Ψ') : Known (H.atLeast j Z' Ψ') :=
  h.under (X := (Option.elim · Ψ Z)) (Y := (Option.elim · Ψ' Z'))
    (fun _ d => H.usingInside (Z := Z) (Z' := Z') (Ψ := Ψ) (Ψ' := Ψ') j (fun p => d (some p)) (d none)) (Option.rec g f)

open Classical in
/-- A disjunction is the threshold 1. -/
@[efficient] def one (H : Holes F P) (Z : P → Line F) (Ψ : Line F) : (⋁ p, Z p) ⊢ H.atLeast 1 Z Ψ :=
  linear (.any F P) (H.threshold 1) (A := fun p => Z p) (B := fun k => Sum.elim Z (fun _ => Ψ) k.1)
    (fun t : P × Fin H.E.dim => t.1) (fun t => (.inl t.1, t.2)) (fun t => H.E.coord 1 t.2) (fun t => .refl (Z t.1))
    fun s c sum => shares_threshold.2 fun m hm => by
      obtain rfl : m = 0 := by omega
      simp [corrected, moment, Extension.shares, Fintype.sum_prod_type, ite_and, ← Gate.shares_any.1 sum,
        mul_comm _ (c _), mul_smul, ← Finset.smul_sum, Algebra.algebraMap_eq_smul_one]

/-- If the threshold exceeds the number of holes, a sharing without errors is a sharing of 0. Its first moments vanish, so by
Vandermonde's determinant all its entries do. -/
theorem secret_eq_zero (H : Holes F P) (many : Fintype.card P < j) {s : H.E.K} {c : P ⊕ Fin j → H.E.K} (h : Counts H.label s c)
    (errors : ∀ m, c (.inr m) = 0) : s = 0 := by
  let hole := (Fintype.equivFin P).symm
  have entries : ∀ p, c (.inl p) = 0 := hole.surjective.forall.2 <| congrFun <|
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (H.injective.comp hole.injective) fun m => by
      simpa [corrected, moment, errors, ← hole.sum_comp, show m + 1 ≠ j by omega] using h m (by omega)
  simpa [corrected, moment, errors, entries, show j - 1 + 1 = j by omega] using (h (j - 1) (by omega)).symm

/-- **The pigeonhole principle:** one cannot count more than all the holes. -/
@[efficient] def overflow (H : Holes F P) (j : ℕ) (Z : P → Line F) (Ψ : Line F) (many : Fintype.card P < j) :
    H.atLeast j Z Ψ ⊢ Ψ :=
  needed (H.threshold j) (fun k => Sum.elim Z (fun _ => Ψ) k.1) (fun t : Fin j × Fin H.E.dim => (.inr t.1, t.2))
    (fun s c h zero => (algebraMap F H.E.K).injective <| by
      rw [map_zero, H.secret_eq_zero many (shares_threshold.1 h) fun m => by simp [Extension.shares, fun b => zero (m, b)]]) ≫
  contract _ Ψ

end Holes

end AnyHardCode
