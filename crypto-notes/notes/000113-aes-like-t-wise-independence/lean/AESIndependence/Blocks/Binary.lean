import Shared.Algebra.Fields.Defs
import Shared.LinearAlgebra.Subspaces

/-!
# Vector spaces over the field with two elements
-/

noncomputable section
namespace AESIndependence.Binary
open Module

variable {V W : Type} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]

theorem bit_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide

theorem add_cancel (v w : V) : v + w + w = v := by rw [add_assoc, ZModModule.add_self, add_zero]

theorem add_eq_zero {v w : V} : v + w = 0 ↔ v = w := by rw [add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self]

/-! ## Forms -/

theorem exists_form {u w : V} (hu : u ≠ 0) (h : u ≠ w) : ∃ φ : Dual (ZMod 2) V, φ u = 1 ∧ φ w = 0 := by
  have outside : u ∉ Submodule.span (ZMod 2) {w} := fun mem => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 mem
    rcases bit_cases c with rfl | rfl <;> simp at hu h
  obtain ⟨φ, one, zero⟩ := Submodule.exists_dual_eq_one_of_notMem outside
  exact ⟨φ, one, zero w (Submodule.subset_span rfl)⟩

/-- Some form that is not zero vanishes on any `n` vectors of a space with more than `n` bits. -/
theorem exists_form_vanishing [Fintype V] {n : ℕ} (s : Fin n → V) (h : 2 ^ n < Fintype.card V) :
    ∃ (φ : Dual (ZMod 2) V) (v : V), φ v = 1 ∧ ∀ i, φ (s i) = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, v ∉ Submodule.span (ZMod 2) (Set.range s) := by
    by_contra! all
    have := Fintype.card_le_of_surjective (fun c : Fin n → ZMod 2 => ∑ i, c i • s i)
      fun v => (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 (all v)
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
    omega
  obtain ⟨φ, one, zero⟩ := Submodule.exists_dual_eq_one_of_notMem hv
  exact ⟨φ, v, one, fun i => zero _ (Submodule.subset_span ⟨i, rfl⟩)⟩

/-- An additive function of the forms is the evaluation at a vector. -/
theorem exists_eval [Fintype V] (χ : Dual (ZMod 2) V →+ ZMod 2) : ∃ u, ∀ φ, χ φ = φ u :=
  ⟨_, fun φ => (apply_evalEquiv_symm_apply (ZMod 2) V φ (χ.toZModLinearMap 2)).symm⟩

/-! ## Spaces of the same size -/

theorem card_eq [Fintype V] : Fintype.card V = 2 ^ finrank (ZMod 2) V := by
  rw [card_eq_pow_finrank (K := ZMod 2), ZMod.card]

theorem nonempty_equiv [Fintype V] [Fintype W] (h : Fintype.card V = Fintype.card W) : Nonempty (V ≃+ W) := by
  rw [card_eq, card_eq (V := W)] at h
  exact ⟨(LinearEquiv.ofFinrankEq V W (Nat.pow_right_injective le_rfl h)).toAddEquiv⟩

variable (V) in
/-- Any space of bits can be identified with a field. -/
theorem exists_field [Fintype V] [Nontrivial V] : ∃ (K : Type) (_ : Field K) (_ : Fintype K), Nonempty (V ≃+ K) := by
  have pos : finrank (ZMod 2) V ≠ 0 := finrank_pos.ne'
  exact ⟨GaloisField 2 (finrank (ZMod 2) V), inferInstance, inferInstance,
    nonempty_equiv (by rw [GaloisField.fintype_card 2 _ pos, card_eq])⟩

end AESIndependence.Binary
