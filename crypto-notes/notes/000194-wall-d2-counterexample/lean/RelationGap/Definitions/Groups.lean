import Mathlib

/-!
# The group G, and the notions from group theory

Free groups, normal closures, commutator subgroups, perfect groups and group rings are Mathlib's.
-/

noncomputable section

namespace RelationGap

/-! ## The group G = F/R -/

inductive Generator | a | b | u | v | t
  deriving DecidableEq

/-- The free group on a, b, u, v, t. -/
abbrev F : Type := FreeGroup Generator

namespace F

def a : F := .of .a
def b : F := .of .b
def u : F := .of .u
def v : F := .of .v
def t : F := .of .t

end F

open F in
/-- The relators r₁, …, r₅, numbered from 0. -/
def relator : Fin 5 → F
  | 0 => a * b * a * (b * a * b)⁻¹
  | 1 => u * v * u * (v * u * v)⁻¹
  | 2 => u * (a * b⁻¹)⁻¹
  | 3 => t * a * t⁻¹ * ((u * v) ^ 3)⁻¹
  | 4 => a ^ 2

/-- The relators r₁, …, r₄. -/
def firstFour (i : Fin 4) : F := relator i.castSucc

/-- The normal closure of the five relators. -/
abbrev R : Subgroup F := Subgroup.normalClosure (Set.range relator)

/-- The normal closure of the first four. -/
abbrev N : Subgroup F := Subgroup.normalClosure (Set.range firstFour)

/-- G = ⟨a, b, u, v, t | aba = bab, uvu = vuv, u = ab⁻¹, tat⁻¹ = (uv)³, a² = 1⟩. -/
abbrev G : Type := F ⧸ R

/-! ## Properties of groups -/

variable (Γ : Type) [Group Γ]

/-- Some subgroup of finite index is free. -/
def IsVirtuallyFree : Prop := ∃ H : Subgroup Γ, H.FiniteIndex ∧ IsFreeGroup H

/-- The group has a presentation with `n` generators and `m` relators. -/
def HasPresentation (n m : ℕ) : Prop :=
  ∃ r : Fin m → FreeGroup (Fin n), Nonempty (PresentedGroup (Set.range r) ≃* Γ)

/-! ## The relation module -/

variable {Γ} (H : Subgroup Γ) [H.Normal]

/-- The action of Γ/H on H/[H,H] by conjugation. The last theorem of this file describes it, so the construction need not
be read. -/
def conjugation : Representation ℤ (Γ ⧸ H) (Additive (Abelianization H)) :=
  have ext {f g : Module.End ℤ (Additive (Abelianization H))} (h : ∀ r, f (.ofMul (.of r)) = g (.ofMul (.of r))) : f = g :=
    LinearMap.ext (Quot.ind h)
  QuotientGroup.lift H
    { toFun g := (Abelianization.map (MulAut.conjNormal g).toMonoidHom).toAdditive.toIntLinearMap
      map_one' := ext (by simp)
      map_mul' _ _ := ext (by simp) }
    fun g hg => ext fun r => by simp [MulAut.conjNormal_val (h := (⟨g, hg⟩ : H))]

/-- The relation module H/[H,H] of a normal subgroup H of Γ. It is a module over the group ring ℤ[Γ/H]. -/
abbrev RelationModule : Type := (conjugation H).asModule

variable {H}

/-- The class of an element of H. -/
def RelationModule.of (r : H) : RelationModule H := Additive.ofMul (Abelianization.of r)

/-- The class of g acts by r ↦ g r g⁻¹. -/
theorem RelationModule.smul_of (g : Γ) (r : H) :
    MonoidAlgebra.of ℤ (Γ ⧸ H) g • of r = of ⟨g * r * g⁻¹, ‹H.Normal›.conj_mem r r.2 g⟩ :=
  LinearMap.congr_fun ((conjugation H).asAlgebraHom_of g) _

end RelationGap
