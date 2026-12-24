import PolyMultipliers.ProductSpaces
import PolyMultipliers.ShortMultipleIndependence
/-! The hash with a shorter key. -/
open Polynomial Finset Module
open scoped Classical
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {K F : Type} [Field K] [Field F] [Algebra K F] [Fintype F] {d n : ℕ}

lemma curve_sum {p : Fin d → F[X]} (hp : LinearIndependent F p) (hn : ∀ a, (p a).natDegree ≤ n) (c : ℕ) :
    ∀ (N : Submodule F (Fin d → F)) (b : Fin d → F), finrank F N + c ≤ d →
      Pr (fun κ : Fin c → F × F => b + ∑ i, (κ i).2 • (fun a => (p a).eval (κ i).1) ∈ N) ≤
        ((n + 1) / Fintype.card F) ^ c := by
  induction c with
  | zero => exact fun _ _ _ => (Pr_le_one _).trans_eq (pow_zero _).symm
  | succ c ih =>
    intro N b h
    obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top N (lt_top_iff_ne_top.2 fun e => by
      rw [e, finrank_top, finrank_fin_fun] at h; omega)
    have h0 : ∑ a, φ (Pi.single a 1) • p a ≠ 0 := fun e => hφ (LinearMap.pi_ext' fun a => by
      ext; simpa using Fintype.linearIndependent_iff.1 hp _ e a)
    have h1 := Pr_zero h0 (natDegree_sum_le_of_forall_le _ _ fun a _ =>
      (natDegree_smul_le _ _).trans (hn a))
    rw [← Pr_equiv ((Equiv.prodAssoc _ _ _).symm.trans (Fin.consEquiv fun _ => F × F))]
    simp only [Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Fin.consEquiv, Equiv.coe_fn_mk,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    refine (Pr_prod_le (Bad := fun χ => (fun a => (p a).eval χ) ∈ N)
      (p := ((n + 1) / Fintype.card F) ^ c) (q := ((n + 1) / Fintype.card F) ^ c * (1 / Fintype.card F))
      (by positivity) (by positivity) (fun χ _ => Pr_prod_le' (by positivity) fun u => ?_)
      fun χ hχ => ?_).trans ?_
    · simpa only [add_assoc] using ih N (b + u • fun a => (p a).eval χ) (by omega)
    · have h2 := ih (N ⊔ Submodule.span F {fun a => (p a).eval χ}) b (by
        have := Submodule.finrank_add_le_finrank_add_finrank N (Submodule.span F {fun a => (p a).eval χ})
        have := finrank_span_singleton (K := F) (ne_of_mem_of_not_mem N.zero_mem hχ).symm
        omega)
      rw [Pr_swap]
      refine (Pr_prod_le (q := 0) (by positivity) le_rfl (fun κ _ => ?_) fun κ hκ =>
        (Pr_false fun u hu => hκ ?_).le).trans ((add_zero _).trans_le
          (mul_le_mul_of_nonneg_right h2 (by positivity)))
      · refine (Pr_le_of_card (n := 1) (card_le_one.2 fun u hu u' hu' => by_contra fun e =>
          hχ ((N.smul_mem_iff (sub_ne_zero.2 e)).1 ?_))).trans_eq (by simp)
        simp only [mem_filter, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hu hu'
        simpa [sub_smul] using N.sub_mem hu hu'
      · have := Submodule.sub_mem _ (Submodule.mem_sup_left hu) (Submodule.mem_sup_right
          (Submodule.smul_mem _ u (Submodule.mem_span_singleton_self fun a => (p a).eval χ)))
        simpa [add_left_comm b] using this
    · have h3 : Pr (fun χ : F => (fun a => (p a).eval χ) ∈ N) ≤ n / Fintype.card F := by
        refine le_trans (Pr_mono fun χ hχ => ?_) h1
        rw [← LinearMap.mem_ker.1 (hker hχ), pi_eq_sum_univ' (fun a => (p a).eval χ), map_sum]
        simp [eval_finsetSum, mul_comm]
      rw [pow_succ', add_div (n : ℝ), add_mul, mul_comm (1 / _ : ℝ)]
      gcongr

theorem short_key {s N : ℕ} (τ : ℕ) :
    KeepsRank K (fun (κ : Fin τ → Fin d → F × F) (g : Resp K Unit s N) j =>
      ∑ i, (κ j i).2 * aeval (κ j i).1 (concat g)) d (((s * N : ℕ) / Fintype.card F) ^ (τ * d)) := by
  intro g₀ g hg
  have li := hg.map' concatL concat_ker
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using Pr_le_one _
  have hpos : 0 < s * N := Nat.pos_of_ne_zero fun e => li.ne_zero ⟨0, hd⟩ (show concat _ = 0 by
    simpa [e] using concat_deg (g ⟨0, hd⟩ - g₀))
  have := curve_sum (map_indep (E := F) li) (n := s * N - 1) (fun a => natDegree_map_le.trans
    (natDegree_le_pred (concat_deg _))) d ⊥ 0 (by simp)
  rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos] at this
  rw [mul_comm τ, pow_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (Pr_nonneg _) this τ)
  rw [← Fin.prod_const, ← Pr_pi]
  convert Pr_mono (α := Fin τ → Fin d → F × F) (F := fun κ => ∀ j, 0 + ∑ i, (κ j i).2 • (fun a =>
    ((concatL (g a - g₀)).map (algebraMap K F)).eval (κ j i).1) ∈ (⊥ : Submodule F (Fin d → F))) ?_
  · rfl
  intro κ h j
  rw [zero_add, Submodule.mem_bot]
  funext a
  have := sub_eq_zero.2 (congrFun (h a) j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eval_map_algebraMap, map_sub, mul_sub,
    sum_sub_distrib]
  exact this
end PolyMultLevels
