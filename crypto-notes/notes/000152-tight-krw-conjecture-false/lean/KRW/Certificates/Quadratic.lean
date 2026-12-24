import KRW.Formulas.Arithmetic

/-!
# Systems of quadratic equations

The equations are homogeneous, and a solution has to make one linear form equal to 1; that form is the paper's unknown `z₀`. The
OR of two systems is then their disjoint union, since the zero vector satisfies the equations of the side that is not used.
-/

noncomputable section

namespace KRW

open Complexity Matrix

variable {α β V W H : Type} [Bits α] [Bits β] [Fintype V] [Fintype W]

/-- The quadratic form with the coefficients `K`. -/
def form (K : Matrix V V F2) (z : V → F2) : F2 := z ⬝ᵥ K *ᵥ z

/-- `z` makes the linear form `e` equal to 1 and all the quadratic forms `K h` equal to 0. -/
def Solves (e : V → F2) (K : H → Matrix V V F2) (z : V → F2) : Prop := z ⬝ᵥ e = 1 ∧ ∀ h, form (K h) z = 0

/-- A quadratic system for each `x : α`, whose coefficients are constants or literals in the bits of `x`. -/
structure QuadraticSystem (α : Type) [Bits α] where
  Unknown : Type
  Equation : Type
  [fintypeUnknown : Fintype Unknown]
  [fintypeEquation : Fintype Equation]
  unit : Unknown → F2
  coeff : α → Equation → Matrix Unknown Unknown F2
  computes_coeff : Measure.depth.Computes 0 coeff

namespace QuadraticSystem

attribute [instance] fintypeUnknown fintypeEquation

variable (P : QuadraticSystem α) (Q : QuadraticSystem β) {x : α} {y : β}

def size : ℕ := Fintype.card P.Unknown + Fintype.card P.Equation

theorem lg_unknown_le : lg (Fintype.card P.Unknown) ≤ lg P.size := lg_mono (Nat.le_add_right _ _)
theorem lg_equation_le : lg (Fintype.card P.Equation) ≤ lg P.size := lg_mono (Nat.le_add_left _ _)

def IsSolution (x : α) (z : P.Unknown → F2) : Prop := Solves P.unit (P.coeff x) z

/-- The system that has a solution if either of the two has one. -/
def or : QuadraticSystem (α × β) where
  Unknown := P.Unknown ⊕ Q.Unknown
  Equation := P.Equation ⊕ Q.Equation
  unit := Sum.elim P.unit Q.unit
  coeff x := Sum.elim (fun h => fromBlocks (P.coeff x.1 h) 0 0 0) fun h => fromBlocks 0 0 0 (Q.coeff x.2 h)
  computes_coeff := by
    have zero : Measure.depth.Computes 0 fun _ : α × β => (0 : F2) := .const le_rfl 0
    refine .pi le_rfl fun h => .matrix le_rfl ?_
    rcases h with h | h <;> rintro (i | i) (j | j)
    exacts [((P.computes_coeff.comp_proj fun x : α × β => x.1).apply h).entry i j, zero, zero, zero, zero, zero, zero,
      ((Q.computes_coeff.comp_proj fun x : α × β => x.2).apply h).entry i j]

theorem size_or : (P.or Q).size = P.size + Q.size := by
  change Fintype.card (P.Unknown ⊕ Q.Unknown) + Fintype.card (P.Equation ⊕ Q.Equation) = _
  simp only [size, Fintype.card_sum]
  omega

variable {P Q}

theorem isSolution_or {z : P.Unknown → F2} {w : Q.Unknown → F2} : (P.or Q).IsSolution (x, y) (Sum.elim z w) ↔
    z ⬝ᵥ P.unit + w ⬝ᵥ Q.unit = 1 ∧ (∀ h, form (P.coeff x h) z = 0) ∧ ∀ h, form (Q.coeff y h) w = 0 := by
  change Solves (Sum.elim P.unit Q.unit)
    (Sum.elim (fun h => fromBlocks (P.coeff x h) 0 0 0) fun h => fromBlocks 0 0 0 (Q.coeff y h)) (Sum.elim z w) ↔ _
  simp [Solves, form, fromBlocks_mulVec, sumElim_dotProduct_sumElim]

/-- **Lemma 12.3(ii), (iii).** A solution of one side, padded with zeros, is a solution whatever the other side says. -/
theorem IsSolution.inl {z : P.Unknown → F2} (h : P.IsSolution x z) (y : β) :
    (P.or Q).IsSolution (x, y) (Sum.elim z (0 : Q.Unknown → F2)) := isSolution_or.2 ⟨by simp [h.1], h.2, by simp [form]⟩

theorem IsSolution.inr {w : Q.Unknown → F2} (h : Q.IsSolution y w) (x : α) :
    (P.or Q).IsSolution (x, y) (Sum.elim (0 : P.Unknown → F2) w) := isSolution_or.2 ⟨by simp [h.1], by simp [form], h.2⟩

/-- **Lemma 12.3(i).** -/
theorem IsSolution.cases {z : P.Unknown ⊕ Q.Unknown → F2} (h : (P.or Q).IsSolution (x, y) z) :
    (∃ z, P.IsSolution x z) ∨ ∃ w, Q.IsSolution y w := by
  obtain ⟨z, w, rfl⟩ : ∃ l r, Sum.elim l r = z := ⟨_, _, Sum.elim_comp_inl_inr z⟩
  obtain ⟨one, left, right⟩ := isSolution_or.1 h
  have either : ∀ s t : F2, s + t = 1 → s = 1 ∨ t = 1 := by decide
  exact (either _ _ one).imp (fun e => ⟨z, e, left⟩) fun e => ⟨w, e, right⟩

end QuadraticSystem

end KRW
