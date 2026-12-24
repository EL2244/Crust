import Foundations.Prob.Uniform
import Foundations.PolyTime.Bits.Renaming
import Foundations.PolyTime.Bits.Resize

/-! Proves the existence of maps that pad elements of a space to bit strings of a given width and cut them back,
with cutting reversing padding, including a version where both are additive projections. -/

noncomputable section

namespace Pke.Unif

universe u

variable {α : Type u} {e : α → Tree} {X : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))]
  [∀ a, AddCommGroup (X a)] [∀ a, LinearBits (X a)] {w : α → ℕ}

/-- Cutting reverses padding with zeros, and both maps are additive projections. -/
theorem Listed.exists_padding (h : Listed e fun a => Idx (X a)) (hw : PTime e w) (le : ∀ a, len (X a) ≤ w a) :
    ∃ (pad : ∀ a, X a →+ Fin (w a) → F2) (cut : ∀ a, (Fin (w a) → F2) →+ X a),
      (UProj e fun a => pad a) ∧ (UProj e fun a => cut a) ∧ ∀ a x, cut a (pad a x) = x := by
  obtain ⟨φ, hφ, hφ', ren⟩ := h.exists_isRenaming
  exact ⟨fun a => .mk' (fun x => resize _ _ (φ a x)) fun x y => by rw [(ren a).map_add, map_add],
    fun a => .mk' (fun v => (φ a).symm (resize _ _ v)) fun v v' => by rw [map_add, (ren a).symm.map_add],
    hφ.resize (.len h), hφ'.comp (UProj.id.resize hw), fun a x => by simp [resize_resize (le a)]⟩

variable [∀ a, Coded (X a)] (h : PSpace e X) (hw : PTime e w) (le : ∀ a, len (X a) ≤ w a)
include h hw le

/-- Padding is a projection that sends zero to zero and that cutting reverses; the cut of a uniform string is
a uniform element. -/
theorem PSpace.exists_padding [∀ a, Finite (X a)] :
    ∃ (pad : ∀ a, X a → Fin (w a) → F2) (cut : ∀ a, (Fin (w a) → F2) → X a),
      (PTime (ext e X) fun p => pad p.1 p.2) ∧ (PTime (ext e fun a => Fin (w a) → F2) fun p => cut p.1 p.2) ∧
      ∀ a, IsProj (pad a) ∧ (∀ x, cut a (pad a x) = x) ∧ law (cut a) = unif (X a) ∧ pad a 0 = 0 :=
  let ⟨pad, cut, hpad, hcut, inv⟩ := h.idx.exists_padding hw le
  ⟨fun a => pad a, fun a => cut a, (hpad.pull _ ptree_ext).eval (h.read.pull _ ptree_ext) (by ptime) .var,
    (hcut.pull _ ptree_ext).eval (by ptime) (h.pull _ ptree_ext) .var, fun a => ⟨hpad.isProj a, inv a,
      law_of_surjective (cut a) (Function.LeftInverse.surjective (inv a)), map_zero _⟩⟩

end Pke.Unif
