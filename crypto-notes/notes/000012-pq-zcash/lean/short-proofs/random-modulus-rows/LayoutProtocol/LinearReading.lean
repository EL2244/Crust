import LayoutProtocol.ProjectionSumcheck
/-! The form L is B-linear. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
theorem read_linear {F B E : Type} [Field F] [Field B] [Algebra F B] [Fintype E] {μ k₀ : ℕ} (e : Basis E F B)
    (y : Layout F B (E × Fin μ) μ k₀)
    (hy : ∀ f : B[X], f = ∑ j : E × Fin μ, C (e j.1) * X ^ (j.2 : ℕ) * y.lift (y.cmp f j))
    (p : Fin μ) (ent : F[X] →ₗ[F] F) :
    ∃ Lr : B[X] →ₗ[B] B, ∀ f, Lr f = ∑ u, ent (y.pr (y.cmp f (u, p))) • e u := by
  have du : ∀ (a : B) (q : Fin μ) (u : E), y.cmp (C a * X ^ (q : ℕ)) (u, p) =
      C (if q = p then e.repr a u else 0) := fun a q u => by
    have c : ∀ j, y.cmp (C a * X ^ (q : ℕ)) j = C ((y.cmp (C a * X ^ (q : ℕ)) j).coeff 0) := fun j =>
      eq_C_of_degree_le_zero (Order.le_of_lt_succ (y.cmp_deg j _ 1
        ((degree_C_mul_X_pow_le _ _).trans_lt (by rw [mul_one]; exact_mod_cast q.2))))
    have h := congrArg (coeff · p) (hy (C a * X ^ (q : ℕ)))
    rw [sum_congr rfl fun j _ => by rw [c j, Layout.lift, C_comp, map_C]] at h
    simp only [finsetSum_coeff, coeff_mul_C, coeff_C_mul_X_pow, Fintype.sum_prod_type, Fin.val_inj, ite_mul,
      zero_mul, sum_ite_eq, mem_univ, if_true] at h
    simp only [mul_comm (e _), ← Algebra.smul_def] at h
    have h2 := congrArg (fun b => e.repr b u) h
    simp only [e.repr_sum_self] at h2
    rw [c, ← h2]
    by_cases hq : q = p
    · simp [hq]
    · simp [hq, Ne.symm hq]
  refine ⟨{ toFun f := ∑ u, ent (y.pr (y.cmp f (u, p))) • e u
            map_add' a b := by simp [Layout.cmp, mul_add, add_smul, sum_add_distrib]
            map_smul' c f := ?_ }, fun _ => rfl⟩
  have h : ∀ u, y.cmp (c • f) (u, p) = ∑ u', e.repr (c * e u') u • y.cmp f (u', p) := fun u => by
    conv_lhs => rw [hy f, smul_eq_C_mul, Layout.cmp, mul_sum, mul_sum, map_sum]
    rw [sum_congr rfl fun j _ => show _ = y.cmp f j * y.cmp (C (c * e j.1) * X ^ (j.2 : ℕ)) (u, p) by
      rw [Layout.cmp, Layout.cmp, ← rd_lift, C_mul]; exact congrArg y.rd (by ring)]
    simp only [du]
    simp [Fintype.sum_prod_type, apply_ite C, smul_eq_C_mul, mul_comm]
  simp only [h, map_sum, map_smul, smul_eq_mul, sum_smul, RingHom.id_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u' _ => ?_
  simp only [mul_comm (e.repr _ _), mul_smul, ← smul_sum, e.sum_repr, mul_smul_comm]
end ClaimLayer.LayerProofs
