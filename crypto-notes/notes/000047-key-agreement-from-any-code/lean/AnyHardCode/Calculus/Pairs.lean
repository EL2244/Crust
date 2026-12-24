import AnyHardCode.Calculus.Literals

/-! # Two literals as one

Two objects, each under a mask of its own, are one object for the product of the two groups. So a rule with two literals as
its premises is a rule with one. -/

noncomputable section
namespace AnyHardCode
open Complexity

/-- Pairs of masks act on pairs of objects. -/
scoped instance pairAction {G X : Type} [Group G] [MulAction G X] : MulAction (G × G) (X × X) where
  smul g y := (g.1 • y.1, g.2 • y.2)
  one_smul _ := Prod.ext (one_smul G _) (one_smul G _)
  mul_smul _ _ _ := Prod.ext (mul_smul ..) (mul_smul ..)

@[simp] theorem pair_smul {G X : Type} [Group G] [MulAction G X] (g : G × G) (y y' : X) :
    g • (y, y') = (g.1 • y, g.2 • y') := rfl

section
variable {α : Type} {e : α → Tree} {G X : α → Type} [∀ a, Group (G a)] [∀ a, Coded (G a)]

@[ptime] theorem Masking.Efficient.prod [∀ a, Finite (G a)] {H K : ∀ a, Masking (G a)} (hH : Masking.Efficient e H)
    (hK : Masking.Efficient e K) : Masking.Efficient e fun a => Subgroup.prod (H a) (K a) :=
  ⟨(hH.draw.prod hK.draw).congr fun a =>
    (law_equiv (Subgroup.prodEquiv (H a) (K a)).symm.toEquiv Subtype.val).symm.trans (law_pair Subtype.val Subtype.val)⟩

@[ptime] theorem PAction.pair [∀ a, Coded (X a)] [∀ a, MulAction (G a) (X a)] (h : PAction e G X) :
    PAction e (fun a => G a × G a) fun a => X a × X a :=
  ⟨show PTime _ fun p : Σ a, (G a × G a) × X a × X a => (p.2.1.1 • p.2.2.1, p.2.1.2 • p.2.2.2) by polytime⟩

end

/-- Two literals as one, on pairs of objects. -/
@[efficient] def pairLiterals {F G X : Type} [Field F] [Fintype F] [Coded F] [Group G] [Finite G] [Coded G] [MulAction G X]
    [Finite X] [Coded X] (H H' : Masking G) (y₀ y₁ y₀' y₁' : X) :
    literal F H y₀ y₁ ⋏ literal F H' y₀' y₁' ⊢ literal F (Subgroup.prod H H') (y₀, y₀') (y₁, y₁') :=
  combine H H' y₀ y₁ y₀' y₁' _ _ _ (fun y y' => (y, y')) (fun h hh h' hh' => ⟨⟨(h, h'), hh, hh'⟩, rfl⟩)
    fun h hh h' hh' => ⟨⟨(h, h'), hh, hh'⟩, rfl⟩

end AnyHardCode
