import AESIndependence.Rounds.Mixes

/-!
# Conjugate subgroups

`after g X` is the group `g⁻¹ X g`: what `X` does after `g`, seen from before `g`.
-/

namespace OptimalRounds
open AESIndependence
open Subgroup (normalizer)

variable {G : Type} [Group G] (g h : G) (X Y : Subgroup G)

theorem after_eq_map : after g X = X.map (MulAut.conj g).symm.toMonoidHom := Subgroup.comap_equiv_eq_map_symm' _ X

theorem after_sup : after g (X ⊔ Y) = after g X ⊔ after g Y := by simp only [after_eq_map, Subgroup.map_sup]

theorem after_inf : after g (X ⊓ Y) = after g X ⊓ after g Y := rfl

theorem after_after : after g (after h X) = after (h * g) X := by ext; simp [mem_after, mul_assoc]

theorem after_one : after 1 X = X := by ext; simp [mem_after]

variable {g X Y}

theorem after_le_after : after g X ≤ after g Y ↔ X ≤ Y :=
  Subgroup.comap_le_comap_of_surjective (MulAut.conj g).surjective

theorem after_le_iff : after g X ≤ Y ↔ ∀ x ∈ X, g⁻¹ * x * g ∈ Y := by
  rw [after_eq_map, Subgroup.map_le_iff_le_comap]
  rfl

theorem after_eq_self (normalizes : g ∈ normalizer X) : after g X = X := Subgroup.ext fun x => (normalizes x).symm

theorem le_normalizer_of_after (h : ∀ y ∈ Y, after y X ≤ X) : Y ≤ normalizer X :=
  Subgroup.le_normalizer_iff.2 fun y hy => by simpa using after_le_iff.1 (h y⁻¹ (Y.inv_mem hy))

end OptimalRounds
