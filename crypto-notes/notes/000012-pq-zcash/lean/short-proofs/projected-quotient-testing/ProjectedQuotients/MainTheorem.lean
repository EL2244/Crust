import ProjectedQuotients.ClosedFormBound
import ProjectedQuotients.MainTheoremDefinitions
/-! The main theorem. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono Pr_false IsGenerator)
variable {B K W : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] {Dom : Finset B}

lemma solves_iff {d : ℕ} {U : Dom → W → B} {ξ : K} {ψ : W → K} {v : K} {M : B[X]} [Finite (AdjoinRoot M)]
    {ψ' : W → AdjoinRoot M} {v' : AdjoinRoot M} {S : Finset Dom} (hd : d ≤ #S) {φ : Vec B W} :
    φ ∈ NS d Subtype.val U ∅ (fun i => (AEval.of B K ξ (ψ i), AEval.of B _ (AdjoinRoot.root M) (ψ' i)))
      (AEval.of B K ξ v, AEval.of B _ (AdjoinRoot.root M) v') S ↔
      Solves (d + 1) U ξ ψ v ψ' v' S φ.1 φ.2 := by
  rw [mem_NS, VS, mem_Lev, defect_pair, defect_alg, defect_alg, Prod.mk_eq_zero, LinearEquiv.map_eq_zero_iff,
    LinearEquiv.map_eq_zero_iff, sub_eq_zero, sub_eq_zero, show d + (#S - d) = #S by omega]
  simp only [Solves, AdjoinRoot.aeval_eq, mul_comm (ψ _), mul_comm (ψ' _), notMem_empty, false_imp_iff,
    implies_true, and_true, and_assoc, Nat.add_sub_cancel]
  rfl

theorem main_thm (U : Dom → W → B) {k r As c' : ℕ} {ε : ℝ} (hn : 2 * As ≤ #Dom) (hA : k + r < As) (hk : 2 ≤ k)
    (hc : 2 ≤ c') (hr : 1 ≤ r) (he : r < finrank B K) (hε : 0 < ε) :
    Pr (fun o : gens B K × (W → K) => ¬ ∀ v : K, ∃ φs, ∀ (M : B[X]) [Finite (AdjoinRoot M)],
      (∀ p, Irreducible p → p ∣ M → c' ≤ p.natDegree) → ∀ ψ' v',
      Pr (fun γ : K × AdjoinRoot M →ₗ[B] Fin 2 → B => ¬ Finds k U o.1.1 o.2 v ψ' v' As r c' φs γ) ≤
        bb #Dom (k - 1) As (r + 1) / Fintype.card B ^ (2 * r + 2) + 2 * ε + 1.3 / Fintype.card B ^ (2 * c')) ≤
      (k + 2 * r) / #(gens B K) * (7 * (r + 1) / ε * ((#Dom).choose k / As.choose k)) ^ 2 +
        2 * (r + 1) * bb #Dom (k - 1) As (r + 2) / (ε * Fintype.card B ^ finrank B K) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  have hQ := card_le_univ Dom
  have hK : Fintype.card K = Fintype.card B ^ finrank B K := Module.card_eq_pow_finrank
  have hg : ∀ ξ ∈ gens B K, IsGenerator B ξ := fun ξ h => (mem_filter.1 h).2
  have a0 : 0 < #(gens B K) := by
    obtain ⟨ξ, h⟩ := Field.exists_primitive_element_of_finite_top B K
    exact card_pos.2 ⟨ξ, mem_filter.2 ⟨mem_univ _, h⟩⟩
  have T := long_sample (x := (Subtype.val : Dom → B)) (U := U) (d := d) (n := #Dom) (s := 2) (As := As) (r := r)
    (r₀ := c' - 1) (ψ := fun y : W → K => y) ∅ (by simp) hA.le hc (by omega) hg (by positivity) delta_unif hε hε
  rw [hK, Nat.cast_pow] at T
  refine le_trans (Pr_mono fun o => mt fun h v => ?_) (T.trans ((epsLong_closed hQ hn hA hε a0
    (hK ▸ card_le_univ _) (sum_nonneg fun t ht => mul_nonneg (LL_nonneg (by
      have := (mem_filter.1 ht).2; omega)) (le_min hε.le (wt_nonneg ..)))).trans_eq (by simp)))
  obtain ⟨φs, h1, h2⟩ := h (AEval.of B K _ v)
  refine ⟨φs, fun M _ hM ψ' v' => ?_⟩
  have g1 := (gap_field (hg _ o.1.2)).mono (show 2 ≤ finrank B K by omega)
  have g2 := gap_adjoin hM
  let L : (K × AdjoinRoot M) ≃ₗ[B] (AEval B K o.1.1 × AEval B (AdjoinRoot M) (AdjoinRoot.root M)) ×
      ((∅ : Finset W) → B) := ((AEval.of B K o.1.1).prodCongr (AEval.of B _ _)).trans LinearEquiv.prodUnique.symm
  have h3 := h2 _ g2 (fun i => AEval.of B _ _ (ψ' i)) (AEval.of B _ _ v')
  rw [← PolyMultLevels.Pr_equiv (L.arrowCongr (LinearEquiv.refl B (Fin 2 → B))).toEquiv] at h3
  refine le_trans (Pr_mono fun γ => mt fun h g S s0 s1 s2 => ?_) (h3.trans ?_)
  · obtain ⟨⟨D, P⟩, f1, ⟨f2, f3⟩, f4, f5, f6⟩ := h (fun a => ⟨g a, mem_degreeLT.2 (s0 a)⟩) S
      Subtype.val_injective.injOn s1 fun p hp a => by
        refine (s2 p hp a).trans ?_
        rw [word, quo_pair g1 (g2.mono hc), quo_alg g1, quo_alg (g2.mono hc), Ring.inverse_eq_inv', div_eq_mul_inv]
        rfl
    have hd : d ≤ #S := by omega
    obtain ⟨n1, n2⟩ := (PinProtocolCounts.nrm_le (κ := d) (π := (D, P))).1 f2
    refine ⟨D, P, f1, (h1 _ f1).1, ?_, fun D₁ P₁ h => ?_, ?_, (PolyMultLevels.deg_lt_iff _ _).2 (.inr (by simp only at n1; omega)),
      fun i => (PolyMultLevels.deg_lt_iff _ _).2 (.inr (by have := n2 i; simp only at this; omega)), ?_⟩
    · obtain ⟨χ, c1, c2⟩ := (Submodule.ne_bot_iff _).1 f5
      exact ⟨χ.1, χ.2, fun e => c2 (Lev_det Subtype.val_injective.injOn (by omega) (NS_le c1) e),
        (solves_iff hd).1 c1⟩
    · obtain ⟨f, e⟩ := f6 (D₁, P₁) ((solves_iff hd).2 h)
      exact ⟨f, congrArg Prod.fst e, congrFun (congrArg Prod.snd e)⟩
    · have hc : #{p ∈ S | Fits Subtype.val U (D, P) p} + #{p ∈ S | ¬ Fits Subtype.val U (D, P) p} = #S :=
        card_filter_add_card_filter_not _
      refine le_trans (show _ ≤ #{p ∈ S | Fits Subtype.val U (D, P) p} by omega) (card_le_card fun p hp => ?_)
      obtain ⟨p1, p2⟩ := mem_filter.1 hp
      have hD : D.eval p.1 ≠ 0 := (isFrac_iff.1 (h1 _ f1).1).ne (v := U) (PinProtocolCounts.mem_Ag.2 p2)
      exact mem_filter.2 ⟨p1, hD, fun i => eq_div_of_mul_eq hD ((mul_comm _ _).trans (p2 i))⟩
    · rw [defect_alg, LinearEquiv.map_eq_zero_iff, sub_eq_zero] at f4
      simpa only [AdjoinRoot.aeval_eq, mul_comm (ψ' _)] using f4
  · have := w0_two (show 4 ≤ Fintype.card B by omega) hQ
    rw [epsG, show min (c' - 1 + 1) c' = c' by omega, add_assoc _ ε ε, ← two_mul]
    refine add_le_add le_rfl (div_le_div_of_nonneg_right (this.trans (by norm_num)) (by positivity))
end ProjQuotientTest
