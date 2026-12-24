import Shared.Algebra.Fields.Trace

/-! Every linear map on a subspace of dimension `d` is a linearized polynomial with `d` terms. In particular, the
polynomial that vanishes exactly on a subspace is linearized. -/

noncomputable section

open Finset Polynomial Module

namespace FiniteField

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]

theorem exists_linearized_of_injective {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ι : V →ₗ[K] L)
    (hι : Function.Injective ι) (f : V →ₗ[K] L) :
    ∃ c : Fin (finrank K V) → L, ∀ x, f x = ∑ i, c i * ι x ^ Fintype.card K ^ (i : ℕ) := by
  have b := finBasis K V
  obtain ⟨N, hN⟩ := exists_mul_moore_eq_one (b.linearIndependent.map' ι (LinearMap.ker_eq_bot.2 hι))
  obtain ⟨c, hc⟩ : ∃ c : Fin (finrank K V) → L, ∀ j, ∑ i, c i * ι (b j) ^ Fintype.card K ^ (i : ℕ) = f (b j) := by
    have := Matrix.vecMul_one fun j => f (b j)
    rw [← hN, ← Matrix.vecMul_vecMul] at this
    exact ⟨_, congrFun this⟩
  refine ⟨c, fun x => ?_⟩
  rw [← b.sum_repr x]
  simp only [map_sum, map_smul, ← hc, sum_pow_card_pow, _root_.smul_pow, pow_card_pow, mul_sum, mul_smul_comm, Finset.smul_sum]
  exact sum_comm

theorem exists_linearized [FiniteDimensional K L] (f : L →ₗ[K] L) :
    ∃ c : Fin (finrank K L) → L, ∀ x, f x = ∑ i, c i * x ^ Fintype.card K ^ (i : ℕ) :=
  exists_linearized_of_injective LinearMap.id Function.injective_id f

/-- The subspace polynomial: the product of `X - v` over a subspace of dimension `d` is `X ^ q ^ d` plus lower
terms `X ^ q ^ i`. -/
theorem exists_prod_X_sub_C_eq_linearized (V : Submodule K L) [Fintype V] : ∃ c : Fin (finrank K V) → L,
    ∏ v : V, (X - C (v : L)) = X ^ Fintype.card K ^ finrank K V - ∑ i, C (c i) * X ^ Fintype.card K ^ (i : ℕ) := by
  classical
  obtain ⟨c, hc⟩ := exists_linearized_of_injective V.subtype Subtype.val_injective
    ((frobeniusAlgHom K L ^ finrank K V).toLinearMap.comp V.subtype)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, frobeniusAlgHom_pow_apply, Submodule.subtype_apply] at hc
  have hd : (∑ i, C (c i) * X ^ Fintype.card K ^ (i : ℕ)).natDegree < Fintype.card K ^ finrank K V :=
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans
      (Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right Fintype.one_lt_card i.2))).trans_lt
      (Nat.sub_lt (Nat.pow_pos Fintype.card_pos) one_pos)
  refine ⟨c, (eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _)
    (monic_X_pow_sub (degree_le_natDegree.trans_lt (by exact_mod_cast hd))) ?_ ?_).symm⟩
  · rw [← prod_image (f := fun a : L => X - C a) (g := fun v : V => (v : L)) Subtype.val_injective.injOn]
    exact prod_X_sub_C_dvd_of_eval_eq_zero (forall_mem_image.2 fun v _ => by simp [eval_finsetSum, hc v])
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow]), natDegree_X_pow,
      natDegree_finsetProd_X_sub_C_eq_card, card_univ, Module.card_eq_pow_finrank (K := K) (V := V)]

end FiniteField
