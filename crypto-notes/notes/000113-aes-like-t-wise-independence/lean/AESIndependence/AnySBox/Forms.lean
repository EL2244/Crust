import AESIndependence.Angles.Characters
import AESIndependence.Blocks.Binary

/-!
# Linear forms on the bits of a word

A character of a group of linear maps is tested on the maps of rank one, `x ↦ α x • v`. As a function of `v` it is a
form, and as a function of the form `α` it is evaluation at some vector.
-/

noncomputable section
namespace AESIndependence.AnySBox
open Finset

variable {D V W F : Type} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W] [Field F]

theorem exists_form (χ : Character (D → V)) (s : D → ZMod 2) : ∃ β : Character V, ∀ v, χ (fun x => s x • v) = β v :=
  ⟨χ.comp (.mk' (fun v x => s x • v) fun _ _ => funext fun _ => smul_add _ _ _), fun _ => rfl⟩

theorem exists_vector [Finite W] (χ : Character (D → V)) (π : D → W) (v : V) :
    ∃ z : W, ∀ α : Character W, χ (fun x => α (π x) • v) = α z :=
  let onForms : Character (Module.Dual (ZMod 2) W) :=
    χ.comp (.mk' (fun α x => α (π x) • v) fun _ _ => funext fun _ => add_smul _ _ _)
  ⟨_, fun α => (Module.apply_evalEquiv_symm_apply (ZMod 2) W (α.toZModLinearMap 2) (onForms.toZModLinearMap 2)).symm⟩

theorem mem_of_forms {Y : AddSubgroup W} {z : W} (h : ∀ α : Character W, (∀ y ∈ Y, α y = 0) → α z = 0) : z ∈ Y := by
  by_contra out
  obtain ⟨α, one, zero⟩ := exists_character ZModModule.add_self out
  exact one_ne_zero (one.symm.trans (h α zero))

theorem exists_subspace [Fintype W] {w : ℕ} (h : 2 ^ w ≤ Fintype.card W) : ∃ Y : AddSubgroup W, Nat.card Y = 2 ^ w := by
  obtain ⟨Y, card⟩ := Sylow.exists_subgroup_card_pow_prime_of_le_card (n := w) Nat.prime_two
    (ZModModule.isPGroup_multiplicative (G := W)) (by simpa using h)
  exact ⟨Y.toAddSubgroup', card⟩

/-- A form vanishes on at least half of the vectors. -/
theorem one_div_card_ker_le [Fintype F] (α : Character F) : 1 / (Nat.card α.ker : ℝ) ≤ 2 / Fintype.card F := by
  rw [div_le_div_iff₀ (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_pos.2 Fintype.card_pos), one_mul,
    ← Nat.card_eq_fintype_card, ← α.ker.index_mul_card, AddSubgroup.index_ker]
  exact_mod_cast Nat.mul_le_mul_right _ (α.range.card_le_card_addGroup.trans_eq (Nat.card_zmod 2))

/-- In a field, the multiples of one form that is not zero tell all elements apart. -/
theorem eq_of_forms {β : Character F} {w u u' : F} (hβ : β w ≠ 0) (h : ∀ c, β (c * u) = β (c * u')) : u = u' := by
  by_contra ne
  refine hβ ?_
  rw [← div_mul_cancel₀ w (sub_ne_zero.2 ne), mul_sub, map_sub, h, sub_self]

/-- At most a fraction `1 / |Y|` of these multiples have a given restriction to the subspace `Y`. -/
theorem card_restriction_le [Fintype F] {β : Character F} {w : F} (hβ : β w ≠ 0) (Y : AddSubgroup F) (r : F → ZMod 2)
    (S : Finset F) (hS : ∀ c ∈ S, ∀ y ∈ Y, β (c * y) = r y) : (#S * Nat.card Y : ℝ) ≤ Fintype.card F := by
  classical
  obtain rfl | ⟨c₀, h₀⟩ := S.eq_empty_or_nonempty
  · simp
  let form (c : F) : Character Y := .mk' (fun y => β (c * y) - β (c₀ * y)) fun _ _ => by
    simp only [AddSubgroup.coe_add, mul_add, map_add]; ring
  have value (c : F) (y : Y) : form c y = β (c * y) - β (c₀ * y) := rfl
  calc (#S * Nat.card Y : ℝ) = ∑ c ∈ S, ∑ y, bitSign (form c y) := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_congr rfl fun c hc => ?_
        have zero : form c = 0 := AddMonoidHom.ext fun y => sub_eq_zero.2 ((hS c hc y y.2).trans (hS c₀ h₀ y y.2).symm)
        rw [sum_character, Nat.card_eq_fintype_card, ite_eq_left zero]
    _ ≤ ∑ c, ∑ y, bitSign (form c y) :=
      sum_le_sum_of_subset_of_nonneg S.subset_univ fun c _ _ => by rw [sum_character]; split_ifs <;> positivity
    _ = Fintype.card F := by
      rw [sum_comm, Fintype.sum_eq_single (0 : Y)]
      · simp [bitSign_zero]
      intro y hy
      have balanced : ∑ c, bitSign (β (c * y)) = 0 :=
        (sum_character (β.comp (.mulRight (y : F)))).trans <| ite_eq_right fun h =>
          hy (Subtype.ext (eq_of_forms hβ fun c => (DFunLike.congr_fun h c).trans (by simp)))
      simp only [value, bitSign_sub, ← sum_mul, balanced, zero_mul]

end AESIndependence.AnySBox
