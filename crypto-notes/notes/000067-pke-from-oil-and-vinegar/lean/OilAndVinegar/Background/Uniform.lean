import Shared.Probability.Basic
import Shared.Probability.Triangular

/-!
# Uniform distributions on groups

Nearly every claim of the paper that something is uniform comes down to an additive map being onto.
-/

noncomputable section
namespace OilAndVinegar

variable {A B X : Type} [Finite A] [Finite B]

/-- A map with an inverse keeps a uniform point uniform. -/
theorem law_eq_unif_of_inverse [Nonempty A] [Nonempty B] {f : A → B} (g : B → A) (left : ∀ x, g (f x) = x)
    (right : ∀ y, f (g y) = y) : law f = unif B :=
  law_bijective (Function.bijective_iff_has_inverse.2 ⟨g, left, right⟩)

variable [AddCommGroup A] [AddCommGroup B]

/-- An additive map that is onto keeps a uniform point uniform. -/
theorem law_eq_unif_of_additive {f : A → B} (add : ∀ x y, f (x + y) = f x + f y) (onto : ∀ y, ∃ x, f x = y) :
    law f = unif B :=
  law_of_surjective (.mk' f add) onto

/-- A uniform point may be shifted. -/
theorem ex_unif_add (c : A) (φ : A → ℝ) : ((unif A).ex fun x => φ (x + c)) = (unif A).ex φ :=
  ex_unif_comp (law_add_right c) φ

/-- A uniform point of a subgroup. -/
def unifIn (H : AddSubgroup A) : Law A := (unif A).cond (· ∈ H)

theorem unifIn_eq_law (H : AddSubgroup A) : unifIn H = law fun x : H => (x : A) :=
  unif_cond_eq_law (· ∈ H)

@[simp] theorem mem_support_unifIn {H : AddSubgroup A} {x : A} : x ∈ (unifIn H).support ↔ x ∈ H := by
  simp [unifIn_eq_law]

/-- An additive map sends a uniform point of a subgroup to a uniform point of its image. -/
theorem map_unifIn {H : AddSubgroup A} {H' : AddSubgroup B} {f : A → B} (add : ∀ x y, f (x + y) = f x + f y)
    (into : ∀ x ∈ H, f x ∈ H') (onto : ∀ y ∈ H', ∃ x ∈ H, f x = y) : (unifIn H).map f = unifIn H' := by
  have uniform : (law fun x : H => (⟨f x, into x x.2⟩ : H')) = unif H' :=
    law_eq_unif_of_additive (fun x y => Subtype.ext (add x y)) fun y =>
      let ⟨x, hx, eq⟩ := onto y y.2
      ⟨⟨x, hx⟩, Subtype.ext eq⟩
  rw [unifIn_eq_law, unifIn_eq_law, ← law_comp uniform]
  rfl

theorem map_unifIn_eq_unif {H : AddSubgroup A} {f : A → B} (add : ∀ x y, f (x + y) = f x + f y)
    (onto : ∀ y, ∃ x ∈ H, f x = y) : (unifIn H).map f = unif B :=
  (map_unifIn (H' := ⊤) add (fun _ _ => trivial) fun y _ => onto y).trans (Law.cond_eq_self fun _ _ => trivial)

/-- Distinct rows and columns of a uniform matrix form a uniform matrix. -/
theorem law_submatrix_eq_unif {R C R' C' : Type} [Finite R] [Finite C] [Finite R'] [Finite C'] {r : R' → R} {c : C' → C}
    (hr : Function.Injective r) (hc : Function.Injective c) :
    (law fun M : Matrix R C A => M.submatrix r c) = unif (Matrix R' C' A) :=
  letI : Inhabited A := ⟨0⟩
  law_submatrix hr hc

end OilAndVinegar
