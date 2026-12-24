import PlantedXor.Hybrids.Setting
import PlantedXor.Lookup.Lines
import Shared.Complexity.PolyTime.Search.Field

/-!
# The field with `q²` elements, and self-correction, in polynomial time

The field has only polynomially many elements, so everything about it can be found by exhaustive search.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter

variable {D : ℕ} {α : Type} [Setting D α]

/-! ## Digits and addresses -/

/-- An address of `h` digits. -/
abbrev Address (h : ℕ) (a : α) : Type := Fin h → Str (u a)

/-- The nonzero elements of the field. -/
abbrev Scalar (a : α) : Type := {ζ : Str (u a) × Str (u a) // ζ ≠ 0}

/-- All strings of a constant number of digits can be listed. -/
theorem Sized.bits {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] {h : ℕ} (hι : Listed code ι)
    (card : ∀ a, Nat.card (ι a) = h * u a) : Sized (fun a => ι a → F2) h :=
  have le (a : α) : Nat.card (ι a → F2) ≤ q a ^ h := by rw [Nat.card_fun, Nat.card_zmod, card, q, pow_mul']
  ⟨Listed.pi (δ := fun _ _ => F2) hι (.const F2) ((ptime_q.pbound.pow h).of_le le), .of_forall le⟩

theorem card_address (h : ℕ) (a : α) : Nat.card (Address h a) = q a ^ h := by simp [q]

theorem Sized.digit : Sized (fun a : α => Str (u a)) 1 := .bits (.fin ptime_u) (by simp)

theorem Sized.address (h : ℕ) : Sized (fun a : α => Address h a) h :=
  ⟨.piConst (Fin h) Sized.digit.listed, .of_forall fun a => (card_address h a).le⟩

theorem card_scalar_lt (a : α) : Nat.card (Scalar a) < q a ^ 2 := by simp [q, sq]

theorem Sized.scalar : Sized (fun a : α => Scalar a) 2 :=
  have pairs : Sized (fun a : α => Str (u a) × Str (u a)) 2 := Sized.digit.prod Sized.digit
  ⟨Listed.subtype (p := fun _ ζ => ζ ≠ 0) pairs.listed (by ptime), .of_forall fun a => (card_scalar_lt a).le⟩

/-! ## The field -/

/-- A field whose elements are strings of two digits, and whose operations take polynomial time. -/
abbrev FastField (α : Type) [Setting D α] : Type 1 := ComputedExtension code (fun _ => F2) fun a : α => u a + u a

theorem pbound_two_digits : PBound code fun a : α => Fintype.card F2 ^ (u a + u a) :=
  (ptime_q.pbound.pow 2).of_le fun a => by simp [q, pow_add, sq]

theorem nonempty_fastField (α : Type) [Setting D α] : Nonempty (FastField α) :=
  ComputedExtension.of_small (.const F2) (.const F2) (by ptime) (fun a => Nat.add_pos_left (u_pos a) _) pbound_two_digits

namespace FastField
variable (F : FastField α)

instance (a : α) : Algebra F2 (F.L a) := F.algebra a

theorem card (a : α) : Nat.card (F.L a) = q a ^ 2 := by simp [F.card_eq, q, pow_add, sq]

theorem listed : Listed code fun a => F.L a := ComputedExtension.listed F (.const F2) (by ptime) pbound_two_digits

/-- Whatever is computed from the bits of an element is computed from the element. -/
theorem fast_of_bits {Y : α → Type} [∀ a, Coded (Y a)] (f : ∀ a, Str (u a + u a) → Y a) (hf : Fast f := by fast) :
    Fast fun a x => f a (F.coordinates a x) :=
  PTime.substAlong (f := f) hf Sigma.fst ptree_ext (F.ptime_iff.1 PTime.var)

/-- An element is a pair of digits. -/
theorem exists_ofDigits :
    ∃ ε : ∀ a, Str (u a) × Str (u a) ≃+ F.L a, Fast (fun a x => ε a x) ∧ Fast fun a x => (ε a).symm x := by
  let digits (a : α) : F.L a ≃+ Str (u a) × Str (u a) :=
    (F.coordinates a).toAddEquiv.trans (.mk' (Fin.appendEquiv _ _).symm fun _ _ => rfl)
  have hdigits : Fast fun a x => digits a x :=
    F.fast_of_bits fun a x => (fun i : Fin (u a) => x (Fin.castAdd _ i), fun i : Fin (u a) => x (Fin.natAdd _ i))
  exact ⟨fun a => (digits a).symm, (PTime.equiv_symm (φ := fun a => (digits a).toEquiv)
    (Sized.digit.prod Sized.digit).listed (.lam F.listed hdigits)).unlam, hdigits⟩

/-- Some bit of the unit is 1. Reading that bit takes us from the field back to `F2`. -/
theorem exists_bit : ∃ bit : ∀ a, F.L a →+ F2, (∀ a, bit a 1 = 1) ∧ Fast fun a x => bit a x := by
  have unit : PTime code fun a => F.coordinates a 1 := F.ptime_iff.1 F.pfield.mul.one
  obtain ⟨i, hi, ne⟩ := PDec.exists_ptime (p := fun a i => F.coordinates a 1 i ≠ 0) unit.listed
    (PDec.eq unit.unlam (.const 0)).not fun a => Function.ne_iff.1 ((F.coordinates a).map_ne_zero_iff.2 one_ne_zero)
  exact ⟨fun a => .mk' (F.coordinates a · (i a)) (by simp), fun a => F2.eq_one_of_ne_zero (ne a),
    F.fast_of_bits fun a x => x (i a)⟩

end FastField

/-- The scalings and the extension of Lemma 11.2 can be computed. -/
theorem exists_selfCorrects (α : Type) [Setting D α] (h : ℕ) :
    ∃ (scale : ∀ a : α, Scalar a → Address h a × Address h a → Address h a × Address h a)
      (extension : ∀ a : α, Address h a → Address h a × Address h a → F2),
      Fast₂ scale ∧ Fast₂ extension ∧ ∀ᶠ a in large α, SelfCorrects (scale a) (extension a) := by
  obtain ⟨F⟩ := nonempty_fastField α
  obtain ⟨ε, hε, hε'⟩ := F.exists_ofDigits
  obtain ⟨bit, one, hbit⟩ := F.exists_bit
  have add := F.pfield.add
  have mul := F.pfield.mul
  have elements := F.listed
  have digit := (Sized.digit (α := α)).listed
  refine ⟨fun a ζ x => rescale (ε a) ζ x, fun a k x => bit a (lagrange (ε a) k (coordinate (ε a) x)), ?_, ?_, ?_⟩
  · simp only [rescale, coordinate]
    fast
  · simp only [lagrange, coordinate]
    fast
  · filter_upwards [eventually_le_q h] with a few
    have : NeZero (u a) := .of_pos (u_pos a)
    exact selfCorrects_lagrange (ε a) (by simpa [q] using few) (bit a) (one a)

end PlantedXor
