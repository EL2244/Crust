import PolyMultipliers.UniqueDecodingFolds
/-! Limits of the compiler: chosen points, binding before the response, several provers. -/
open Polynomial Finset Module
open scoped Classical
set_option linter.unusedSectionVars false
namespace PolyMultLevels
section
variable {B₀ B I R : Type} [Field B₀] [Field B] [Algebra B₀ B] [Fintype I] [Fintype R] {μ : ℕ}
  {Dom : Finset B}

theorem fibres_fixed (σ : Split B₀ B I μ) (τ : B →ₗ[B₀] B₀) {T : Finset Dom} {ω : B[X]}
    (hT : ∏ x ∈ T, (X - C (x : B)) = ω.comp σ.sg) {g g' : B[X]} (hg : g.degree < (#T + (μ - 1) : ℕ))
    (hg' : g'.degree < (#T + (μ - 1) : ℕ)) (h : ∀ x ∈ T, ev g x = ev g' x) :
    σ.lam τ g = σ.lam τ g' := by
  have hZ := monic_prod_X_sub_C (fun x : Dom => (x : B)) T
  have hd := natDegree_finsetProd_X_sub_C_eq_card T fun x : Dom => (x : B)
  have e := modByMonic_add_div (g - g') (∏ x ∈ T, (X - C (x : B)))
  have h0 : (g - g') %ₘ ∏ x ∈ T, (X - C (x : B)) = 0 := by
    refine eq_zero_of_ev (S := T) ((degree_modByMonic_lt _ hZ).trans_eq (by
      rw [degree_eq_natDegree hZ.ne_zero, hd])) fun x hx => ?_
    rw [eq_sub_of_add_eq e, ev_sub, ev_sub, h x hx, ev_mul, ev_prod,
      prod_eq_zero hx (by simp [ev_X])]
    simp
  rw [h0, zero_add] at e
  have hq : ((g - g') /ₘ ∏ x ∈ T, (X - C (x : B))).degree < (μ - 1 : ℕ) := by
    refine (deg_lt_iff _ _).2 (or_iff_not_imp_left.2 fun hq => ?_)
    have h1 := ((deg_lt_iff _ _).1 (deg_sub_lt hg hg')).resolve_left
      (e ▸ mul_ne_zero hZ.ne_zero hq)
    rw [← e, natDegree_mul hZ.ne_zero hq, hd] at h1
    omega
  have key : ∀ (ω q : B[X]), q.degree < (μ - 1 : ℕ) → σ.lam τ (ω.comp σ.sg * q) = 0 := by
    intro ω q hq
    induction ω using Polynomial.induction_on' with
    | add p p' h h' => rw [add_comp, add_mul, σ.lam_eq, σ.lamOf_add, ← σ.lam_eq, h, h', add_zero]
    | monomial n a =>
      have h1 : (C a * q).degree < (μ - 1 : ℕ) := deg_mul_lt (d := 0) (by simp) hq le_rfl
      rw [monomial_comp, show C a * σ.sg ^ n * q = aeval σ.sg (X ^ n : B₀[X]) * (C a * q) by
        simp; ring, σ.lam_eq, σ.lamOf_semi, σ.lamOf_low _ (deg_lt_mono h1 (by omega))]
      simp [coeff_eq_zero_of_degree_lt hq]
  rw [← sub_add_cancel g g', ← e, σ.lam_eq, σ.lamOf_add, ← σ.lam_eq]
  nth_rewrite 1 [hT]
  rw [key _ _ hq, zero_add]
end

variable {B K W M : Type} [Field B] [Field K] [Algebra B K] [Fintype W] {Dom : Finset B}
  {s k r e N : ℕ}

theorem many_tables {J : Type} (T : J → Finset Dom) (hd : Pairwise fun j j' => Disjoint (T j) (T j'))
    (hT : ∀ j, k + r ≤ #(T j)) (f : J → W → M → B[X]) (hf : ∀ j i c, (f j i c).degree < k)
    (hN : k + e ≤ N) : ∃ U : W → M → Dom → B, ∀ z : Fin s → W → K[X],
      (∀ a i, (z a i).natDegree ≤ e) → ∀ j, ∃ g : Fin s → M → K[X], (∀ a c, (g a c).degree < N) ∧
        T j ⊆ agree 0 U z g ∧
        ∀ i D P, Frac k r (agree 0 U z g) (U i) D P → P = fun c => D * f j i c := by
  let U : W → M → Dom → B := fun i c x => if h : ∃ j, x ∈ T j then ev (f h.choose i c) x else 0
  have hU : ∀ j, ∀ x ∈ T j, ∀ i c, U i c x = ev (f j i c) x := fun j x hx i c => by
    have h : ∃ j, x ∈ T j := ⟨j, hx⟩
    have : h.choose = j := by_contra fun hne => disjoint_left.1 (hd hne) h.choose_spec hx
    simp only [U, dite_eq_left h, this]
  refine ⟨U, fun z hz j => ?_⟩
  have hs : T j ⊆ agree 0 U z fun a c => ∑ i, z a i * (f j i c).map (algebraMap B K) :=
    fun x hx => by simp [agree, ev_sum, ev_map, hU j x hx]
  refine ⟨_, fun a c => deg_sum_lt _ fun i _ =>
    deg_mul_lt (hz a i) (by rw [degree_map]; exact hf j i c) hN, hs, fun i D P h =>
      (h.subset hs).eq_mul (hf j i) ?_⟩
  rw [filter_false_of_mem fun x hx ⟨c, hc⟩ => hc (hU j x hx i c).symm, card_empty, zero_add]
  exact hT j

theorem provers_needed [Fintype B] [Fintype M] {θ : M → B} (hθ : θ.Injective) (hD : ∀ p, θ p ∉ Dom)
    {As : ℕ} (hn : k + r + 1 ≤ #Dom) (hA : As ≤ #Dom) :
    ((Fintype.card M).choose (r + 1) : ℝ) / Fintype.card B ^ (r + 1) ≤
      Pr fun c : Fin (r + 1) → B => ∃ J : Finset M, ¬ ForAllResponses (Dom := Dom) (k + r) As
        (fun (_ : Fin 1) (p : J) x => -θ p ^ (r + 1) / (x - θ p))
        (fun (_ : Unit) (p : J) x => 1 / (x - θ p)) (fun _ _ => ∑ j, C (c j) * X ^ (j : ℕ))
        (CommonDenom k r fun (_ : Unit) (p : J) x => 1 / (x - θ p)) := by
  have hx : ∀ (x : Dom) p, (x : B) - θ p ≠ 0 := fun x p e => hD p (sub_eq_zero.1 e ▸ x.2)
  let z : Finset M → B[X] := fun J => X ^ (r + 1) - ∏ p ∈ J, (X - C (θ p))
  have hz : ∀ J, #J = r + 1 → (z J).degree < (r + 1 : ℕ) := fun J hJ => by
    have hm := monic_prod_X_sub_C θ J
    refine (degree_sub_lt_left ?_ (monic_X_pow _).ne_zero ?_).trans_eq (degree_X_pow _)
    · rw [degree_X_pow, degree_eq_natDegree hm.ne_zero, natDegree_finsetProd_X_sub_C_eq_card, hJ]
    · rw [(monic_X_pow _).leadingCoeff, hm.leadingCoeff]
  have hs : ∀ J, #J = r + 1 → ∑ j : Fin (r + 1), C ((z J).coeff j) * X ^ (j : ℕ) = z J :=
    fun J hJ => (sum_fin (fun n a => C a * X ^ n) (by simp) (hz J hJ)).trans (sum_C_mul_X_pow_eq _)
  have hv : ∀ J p, (z J).eval (θ p) = θ p ^ (r + 1) ↔ p ∈ J := fun J p => by
    simp [z, eval_prod, prod_eq_zero_iff, sub_eq_zero, hθ.eq_iff]
  rw [Pr, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← card_univ, ← card_powersetCard]
  gcongr
  refine card_le_card_of_injOn (fun J j => (z J).coeff j) (fun J hJ => ?_) fun J hJ J' hJ' e => ?_
  · have hJ := (mem_powersetCard.1 hJ).2
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hs J hJ]
    refine ⟨J, fun h => ?_⟩
    obtain ⟨D, hD⟩ := h (fun _ p => z J /ₘ (X - C (θ p))) (fun _ p => by
      refine (deg_lt_iff _ _).2 (or_iff_not_imp_left.2 fun h0 => ?_)
      rw [divByMonic_eq_zero_iff (monic_X_sub_C _), degree_X_sub_C, ← Nat.cast_one, deg_lt_iff,
        not_or] at h0
      have := ((deg_lt_iff _ _).1 (hz J hJ)).resolve_left h0.1
      rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
      omega) univ (fun x _ => by
      simp only [agree, mem_filter, mem_univ, true_and, univ_unique, sum_singleton]
      intro _ p
      have := congrArg (ev · x) (modByMonic_add_div (z J) (X - C (θ p)))
      simp only [modByMonic_X_sub_C_eq_C_eval, (hv J p).2 p.2, ev_add, ev_mul, ev_sub, ev_C, ev_X,
        Algebra.algebraMap_self, RingHom.id_apply] at this ⊢
      have := hx x p
      rw [← ‹_ = ev (z J) x›]
      field_simp
      ring) (by simpa using hA)
    obtain ⟨P, hP⟩ := hD ()
    refine hP.ne (eq_zero_of_degree_lt_of_eval_index_eq_zero J hθ.injOn
      ((deg_lt_iff _ _).2 (Or.inr (by have := hP.degD; omega))) fun p hp => ?_)
    have : D - (X - C (θ p)) * P ⟨p, hp⟩ = 0 := by
      refine eq_zero_of_ev (Dom := Dom) (S := univ) (deg_sub_lt ((deg_lt_iff _ _).2 (Or.inr ?_))
        (deg_mul_lt (natDegree_X_sub_C _).le (hP.degP _) ?_)) fun x hx' => ?_
      · have := hP.degD; simp; omega
      · simpa using hn
      · have := hx x p
        simp only [ev_sub, ev_mul, ev_C, ev_X, ← hP.eq _ x hx', Algebra.algebraMap_self,
          RingHom.id_apply]
        field_simp
        ring
    simp [sub_eq_zero.1 this]
  · have : z J = z J' := by
      rw [← hs J (mem_powersetCard.1 hJ).2, ← hs J' (mem_powersetCard.1 hJ').2]
      exact sum_congr rfl fun j _ => by rw [show (z J).coeff j = (z J').coeff j from congrFun e j]
    ext p
    rw [← hv, this, hv]

theorem provers_each_needed [Fintype B] [Fintype M] {θ : M → B} (hθ : θ.Injective) {As : ℕ}
    (hn : k + 2 * r + 1 ≤ #Dom) (hA : As ≤ #Dom) :
    (Fintype.card M * (Fintype.card B ^ (r + 1) - 1) : ℝ) / Fintype.card B ^ (2 * (r + 1)) ≤
      Pr fun c : Fin 2 → Fin (r + 1) → B => ∃ p : M, ¬ ForAllResponses (Dom := Dom) (k + r) As
        (0 : Fin 1 → Unit → Dom → B) (fun i _ x => ![1, -θ p] i * x ^ (k + r))
        (fun _ i => ∑ j, C (c i j) * X ^ (j : ℕ))
        fun S => ∃ D, Denom k r S (fun (_ : Unit) x => (x : B) ^ (k + r)) D := by
  have e : (Fintype.card M * (Fintype.card B ^ (r + 1) - 1) : ℝ) =
      #((univ : Finset M) ×ˢ (univ.erase (0 : Fin (r + 1) → B))) := by
    rw [card_product, card_erase_of_mem (mem_univ _), Nat.cast_mul,
      Nat.cast_pred (card_pos.2 univ_nonempty)]
    simp
  rw [Pr, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
    Nat.cast_pow, mul_comm 2, e]
  gcongr
  refine card_le_card_of_injOn (fun a => ![θ a.1 • a.2, a.2]) (fun a _ => ?_) fun a ha a' _ e => ?_
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨a.1, fun h => ?_⟩
    obtain ⟨D, P, hP⟩ := h 0 (by simp) univ (fun x _ => by
      simp [agree, ev_sum, mul_assoc, ← mul_sum]; ring) (by simpa using hA)
    have h0 : D * X ^ (k + r) - P () = 0 := by
      refine eq_zero_of_ev (Dom := Dom) (S := univ) (deg_sub_lt (deg_mul_lt (n := k + r + 1) hP.degD
        (by rw [degree_X_pow]; exact_mod_cast Nat.lt_succ_self _) ?_) (deg_lt_mono (hP.degP _) ?_))
        fun x hx => by simp [ev_X, hP.eq () x hx]
      all_goals simp; omega
    have h1 := (deg_lt_iff _ _).1 (hP.degP ())
    rw [← sub_eq_zero.1 h0, natDegree_mul_X_pow _ hP.ne] at h1
    exact h1.elim (mul_ne_zero hP.ne (monic_X_pow _).ne_zero) (by omega)
  · have e1 : a.2 = a'.2 := congrFun e 1
    have e0 : θ a.1 • a.2 = θ a'.1 • a'.2 := congrFun e 0
    rw [← e1] at e0
    exact Prod.ext (hθ (smul_left_injective B (by simpa using ha) e0)) e1
end PolyMultLevels
