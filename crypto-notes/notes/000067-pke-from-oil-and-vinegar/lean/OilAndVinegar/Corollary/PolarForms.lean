import OilAndVinegar.Corollary.QuadraticForms
import OilAndVinegar.Statements

/-!
# The polar forms of a uniform key (Section 1)

Taking polar forms is an additive map from the keys that vanish on `O` onto the lists of bilinear forms that vanish on
`O`. So it sends a uniform key to a uniform list.
-/

noncomputable section
namespace OilAndVinegar
open Matrix Module Quadratic

theorem polarType_allowed {F : Type} [Fintype F] : (polarType F).AllowedOver F := by
  simp [FormType.AllowedOver, polarType]

namespace Corollary
variable {F : Type} [Field F] {o n : ℕ} {O : Submodule F (Fin n → F)}

/-- The polar forms of a public key. -/
def polarForms (P : PublicKey F o n) : Fin o → Matrix (Fin n) (Fin n) F := fun u => (P u).polar

theorem add_publicMap (P P' : PublicKey F o n) (x : Fin n → F) : publicMap (P + P') x = publicMap P x + publicMap P' x :=
  funext fun u => by simp [publicMap]

/-- The public keys that vanish on `O`. -/
def vanishingKeys (o : ℕ) (O : Submodule F (Fin n → F)) : AddSubgroup (PublicKey F o n) where
  carrier := {P | ∀ x ∈ O, publicMap P x = 0}
  zero_mem' := by simp [funext_iff, publicMap]
  add_mem' := by simp +contextual [add_publicMap]
  neg_mem' := by simp [funext_iff, publicMap]

theorem vanishesOn_polar {p : Quadratic F n} (h : ∀ x ∈ O, p.form x = 0) : VanishesOn p.polar O := by
  intro x hx y hy
  simp [dotProduct_polar_mulVec, h x hx, h y hy, h _ (O.add_mem hx hy)]

variable [Fintype F]

/-- A polar form is symmetric, and its value at `(x, x)` is `2 p(x)`, which is zero when `q` is even. -/
theorem isForm_polar (p : Quadratic F n) : IsForm (polarType F) p.polar := by
  unfold polarType
  split_ifs with even <;> rw [IsForm, toBilin'_polar]
  · intro x
    simp [two_eq_zero_iff_even_card.2 even]
  · exact ⟨QuadraticMap.polar_comm p.form⟩

/-- Polar forms have the sign 1, since `-1 = 1` when `q` is even. -/
theorem sign_polarType : ((polarType F).sign : F) = 1 := by
  unfold polarType
  split_ifs with even
  · rw [FormType.sign]
    linear_combination -two_eq_zero_iff_even_card.2 even
  · rfl

/-- A bilinear form that vanishes on `O` is the polar form of a quadratic form that vanishes on `O`. If `Q` is any
quadratic form with this polar form and `π` is a projection onto `O`, then `Q(x) - Q(π x)` will do. -/
theorem exists_polar_eq {M : Matrix (Fin n) (Fin n) F} (form : IsForm (polarType F) M) (vanishes : VanishesOn M O) :
    ∃ p : Quadratic F n, (∀ x ∈ O, p.form x = 0) ∧ p.polar = M := by
  obtain ⟨Q, hQ⟩ : ∃ Q : QuadraticForm F (Fin n → F), ∀ x y, Q (x + y) - Q x - Q y = x ⬝ᵥ M *ᵥ y := by
    obtain ⟨L, rfl⟩ : ∃ L, bar 1 L = M := ⟨_, sign_polarType (F := F) ▸ bar_half polarType_allowed form⟩
    refine ⟨LinearMap.BilinMap.toQuadraticMap L.toBilin', fun x y =>
      (LinearMap.BilinMap.polar_toQuadraticMap x y).trans ?_⟩
    rw [dotProduct_bar_mulVec, one_mul, toBilin'_apply', toBilin'_apply']
  obtain ⟨V, complement⟩ := O.exists_isCompl
  let π := O.projection V complement
  obtain ⟨p, hp⟩ := form_surjective (Q - Q.comp π)
  have value (x) : p.form x = Q x - Q (π x) := by simp [hp]
  refine ⟨p, fun x oil => ?_, toBilin'.injective (LinearMap.ext₂ fun x y => ?_)⟩
  · rw [value, O.projection_apply_of_mem_left complement oil, sub_self]
  · simp only [toBilin'_apply', dotProduct_polar_mulVec, value, π.map_add]
    linear_combination hQ x y - hQ (π x) (π y) -
      vanishes (π x) (O.projection_apply_mem complement x) (π y) (O.projection_apply_mem complement y)

/-- For a fixed oil space, the polar forms of a uniform key are uniform. -/
theorem map_polarForms : (unifIn (vanishingKeys o O)).map polarForms = unifIn (vanishingForms (polarType F) o O) := by
  refine map_unifIn (fun P P' => funext fun u => polar_add (P u) (P' u)) (fun P hP u => ?_) fun M hM => ?_
  · exact ⟨isForm_polar (P u), vanishesOn_polar fun x hx => congrFun (hP x hx) u⟩
  · choose P vanishes polar using fun u => exists_polar_eq (hM u).1 (hM u).2
    exact ⟨P, fun x hx => funext fun u => vanishes u x hx, funext polar⟩

/-! ## Random keys -/

theorem randomKey_eq :
    randomKey F o n = (randomSubspace F o n).bind fun O => (unifIn (vanishingKeys o O)).map fun P => (O, P) := rfl

theorem of_mem_support_randomKey (le : o ≤ n) {P : PublicKey F o n} (h : (O, P) ∈ (randomKey F o n).support) :
    finrank F O = o ∧ ∀ x ∈ O, publicMap P x = 0 := by
  simp only [randomKey_eq, Law.mem_support_bind, Law.mem_support_map, Prod.mk.injEq] at h
  obtain ⟨O, hO, P, hP, rfl, rfl⟩ := h
  exact ⟨(mem_support_randomSubspace le).1 hO, mem_support_unifIn.1 hP⟩

/-- An event that involves only the oil space and the polar forms can be studied on random bilinear forms. -/
theorem pr_polarForms (E : Submodule F (Fin n → F) → (Fin o → Matrix (Fin n) (Fin n) F) → Prop) :
    ((randomKey F o n).pr fun key => E key.1 (polarForms key.2)) =
      (randomSubspace F o n).ex fun O => (unifIn (vanishingForms (polarType F) o O)).pr (E O) := by
  simp only [randomKey_eq, ← map_polarForms, Law.pr_bind, Law.pr_map]

/-- The probability that `finder`, given a random public key, outputs a basis of its oil space. -/
def findRate (finder : PublicKey F o n → Fin o → Fin n → F) : ℝ :=
  (randomKey F o n).pr fun key => Submodule.span F (Set.range (finder key.2)) = key.1

end Corollary

open Corollary in
/-- **The polar forms of a uniform key have the distribution 𝒵(o; n, o).** -/
theorem polar_forms_of_key : PolarFormsOfKey := by
  intro F _ _ o n
  simp only [randomPublicKey, randomKey_eq, randomForms_eq, ← map_polarForms, Law.bind_map, Law.map_map]
  rfl

end OilAndVinegar
