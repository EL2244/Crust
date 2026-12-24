import TractableCSP.Multisorted
import TractableCSP.Induction.ListOfAlgebras

/-!
# The image of an instance under a retraction (Section 5.3, Step 2)

If e is a unary polymorphism with e ∘ e = e, then we can apply e to the domains, to the outputs of the operation and to a
stable family. The family keeps its full level, because this is an image.
-/

noncomputable section
namespace TractableCSP

/-- A map e with e ∘ e = e. -/
structure Retraction (A : Type) where
  map : A → A
  idem : ∀ a, map (map a) = map a

variable {ℓ d k r : ℕ}

namespace Retraction
variable {A : Type} (e : Retraction A)

/-- The image e(A). -/
abbrev Image := {a // e.map a = a}

def toImage (a : A) : e.Image := ⟨e.map a, e.idem a⟩

variable [Alg ℓ A]

/-- The image has the operation e ∘ w. -/
instance : Alg ℓ e.Image := ⟨fun x => e.toImage (w fun i => x i), fun a => Subtype.ext (by simp [toImage, a.2])⟩

theorem taylor (taylor : TaylorAlg A) : TaylorAlg e.Image := taylor.comp Subtype.val e.toImage

theorem noLater [Finite A] : NoLater e.Image A := by
  by_cases identity : ∀ a, e.map a = a
  · exact .inr ⟨e.toImage, fun x => congrArg e.toImage (by simp [toImage, identity]), fun a => ⟨a, Subtype.ext a.2⟩⟩
  · obtain ⟨a, moved⟩ := not_forall.1 identity
    exact .inl (Finite.card_subtype_lt moved)

end Retraction

variable {V : Type} {A : V → Type} [∀ v, Alg ℓ (A v)] {e : ∀ v, Retraction (A v)}

/-- The instance on the images. -/
def Multisorted.retract (I : Multisorted r A) (preserved : I.PreservedBy fun v => (e v).map) :
    Multisorted r fun v => (e v).Image where
  Con := I.Con
  scope := I.scope
  rel c := {x | (fun v => (x v).1) ∈ I.rel c}
  scope_le := I.scope_le
  depends c _ _ agree := I.depends c fun v hv => congrArg Subtype.val (agree v hv)
  closed c x mem := preserved c _ (I.closed c (fun i v => x i v) mem)

variable {I : Multisorted r A} {Z : Family A}

theorem StableFor.retract (family : StableFor d k I Z) (preserved : I.PreservedBy fun v => (e v).map) :
    StableFor d k (I.retract preserved) (Z.map fun v => (e v).toImage) :=
  ⟨family.stable.map _, fun c => Set.image_subset_iff.2 fun z mem => preserved c z (family.satisfies c mem)⟩

theorem Multisorted.PreservedBy.iterate {f : ∀ v, A v → A v} (preserved : I.PreservedBy f) (n : ℕ) :
    I.PreservedBy fun v => (f v)^[n] := by
  induction n with
  | zero => exact fun _ _ mem => mem
  | succ n ih => exact fun c x mem => ih c _ (preserved c x mem)

end TractableCSP
