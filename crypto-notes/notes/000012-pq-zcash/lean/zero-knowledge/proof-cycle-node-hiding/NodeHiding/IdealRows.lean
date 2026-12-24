import NodeHiding.UnseenInnerSteps
/-! Classes of the game of unseen inner steps as terms; ideal lines for the tests. -/
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding

/-- Tm: classes of equal steps.  A child is given bytes or comes from a step; out gives the bytes that a
step makes from its children's bytes in this run (one value, since an attempt reads nothing else).  bs are the bytes of t's children. -/
inductive Made {Tm Sl Ob : Type} (kids : Tm → Sl → Ob ⊕ Tm) (out : Tm → (Sl → Ob) → Ob) : Tm → (Sl → Ob) → Prop
  | mk (t bs) (cs : Sl → Sl → Ob) : (∀ l b, kids t l = .inl b → bs l = b) →
      (∀ l t', kids t l = .inr t' → Made kids out t' (cs l)) → (∀ l t', kids t l = .inr t' → bs l = out t' (cs l)) →
      Made kids out t bs

/-- one attempt a step; a hidden os₁ is a table of seeds, a seed a table of draws -/
def idealRows {X Os D₁ D₂ : Type} (s₀ : Tab Unit Os Unit D₁ D₂ 1) :
    Rows X (Option (X → Tab Unit Os Unit D₁ D₂ 1)) (X → Tab Unit Os Unit D₁ D₂ 1) X (Tab Unit Os Unit D₁ D₂ 1)
      Unit Os Unit D₂ D₁ D₂ 1 :=
  ⟨some, id, fun _ _ => none, fun o _ x => o.elim s₀ (· x), Prod.fst, fun _ _ => (), Prod.snd, id⟩

/-- point and proof are the input bit under one-time pads -/
def toyTwo : Two Unit (ZMod 2) (ZMod 2) (ZMod 2) (ZMod 2) (ZMod 2 × ZMod 2) Unit :=
  ⟨fun _ _ => True, fun _ i d => i + d, fun _ i d d' => (i + d, i + d + d'), fun _ _ => some ()⟩
end NodeHiding
