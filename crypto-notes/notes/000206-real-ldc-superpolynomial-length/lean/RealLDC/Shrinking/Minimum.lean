import RealLDC.Background.LogDet
import RealLDC.Shrinking.Forms

/-!
# The minimization that chooses what to shrink

The function `Ψ` attains its minimum, and there its derivative is nonnegative in every allowed direction.
-/

noncomputable section

namespace RealLDC

open Finset Matrix Filter Topology
open scoped BigOperators ComplexOrder MatrixOrder

variable {𝔽 E : Type} [RCLike 𝔽] {k q : ℕ} {P : Finset (Fin q) → Setoid E} {α : Finset (Fin q) → ℝ}
  {S₀ S : E → Finset (Fin q) → Mat 𝔽 k}

/-- Each block of the partition `P I` has a positive semidefinite matrix, which is `S σ I` for every edge `σ` in it. -/
structure IsBlockwise (P : Finset (Fin q) → Setoid E) (S : E → Finset (Fin q) → Mat 𝔽 k) : Prop where
  posSemidef : ∀ σ I, (S σ I).PosSemidef
  const : ∀ I, ConstOnBlocks (P I) (S · I)

theorem IsBlockwise.const_T (h : IsBlockwise P S) (mono : Monotone P) (I) : ConstOnBlocks (P I) fun σ => T (S σ) I :=
  fun _ _ e => T_congr fun L hL => h.const L (mono hL e)

theorem IsBlockwise.const_Y (h : IsBlockwise P S) (mono : Monotone P) (I) : ConstOnBlocks (P I) fun σ => Y (S σ) I :=
  fun _ _ e => Y_congr fun L hL => h.const L (mono hL e)

/-- The choices: the matrices of the single queries and the empty set are those of `S₀`, and the others are free. -/
structure IsAllowed (P : Finset (Fin q) → Setoid E) (S₀ S : E → Finset (Fin q) → Mat 𝔽 k) : Prop
    extends IsBlockwise P S where
  given : ∀ σ I, #I ≤ 1 → S σ I = S₀ σ I

variable [Fintype E]

/-- The function to be minimized. -/
def Ψ (α : Finset (Fin q) → ℝ) (S : E → Finset (Fin q) → Mat 𝔽 k) : ℝ :=
  ∑ I, α I * 𝔼 σ, (logDet (T (S σ) I) - logDet (B (S σ) I))

/-- An allowed choice that minimizes `Ψ`. -/
structure MinimizesΨ (P : Finset (Fin q) → Setoid E) (α : Finset (Fin q) → ℝ) (S₀ S : E → Finset (Fin q) → Mat 𝔽 k) : Prop
    extends IsAllowed P S₀ S where
  le : ∀ S', IsAllowed P S₀ S' → Ψ α S ≤ Ψ α S'

/-! ## The minimum is attained -/

/-- A bound on `Ψ` bounds each matrix in terms of those above it, and so, from the top down, bounds them all. -/
theorem exists_bound_of_Ψ_le (hα : ∀ I, 0 < α I) (c : ℝ) (I : Finset (Fin q)) :
    ∃ M, ∀ S : E → Finset (Fin q) → Mat 𝔽 k, (∀ σ I, (S σ I).PosSemidef) → Ψ α S ≤ c → ∀ σ, tr (S σ I) ≤ M := by
  induction I using WellFoundedGT.induction with | _ I ih
  choose! M hM using ih
  refine ⟨(tr (1 : Mat 𝔽 k) + ∑ L with I ⊂ L, M L) * Real.exp (c / α I * Fintype.card E), fun S hS le σ => ?_⟩
  have nonneg (I σ) : 0 ≤ logDet (T (S σ) I) - logDet (B (S σ) I) :=
    sub_nonneg.2 (logDet_le_logDet_add (posDef_B (hS σ) I) (hS σ I))
  have term : logDet (T (S σ) I) - logDet (B (S σ) I) ≤ c / α I * Fintype.card E := by
    refine (single_le_sum (fun σ _ => nonneg I σ) (mem_univ σ)).trans ?_
    rw [← Fintype.card_mul_expect, mul_comm]
    refine mul_le_mul_of_nonneg_right ((le_div_iff₀' (hα I)).2 ?_) (Nat.cast_nonneg _)
    exact (single_le_sum (fun I _ => mul_nonneg (hα I).le (expect_nonneg fun σ _ => nonneg I σ)) (mem_univ I)).trans le
  have above : tr (B (S σ) I) ≤ tr (1 : Mat 𝔽 k) + ∑ L with I ⊂ L, M L := by
    rw [B, tr_add, tr_sum]
    exact add_le_add le_rfl (sum_le_sum fun L hL => hM L (mem_filter.1 hL).2 S hS le σ)
  exact (tr_le_exp_logDet_sub (posDef_B (hS σ) I) (hS σ I)).trans (mul_le_mul above (Real.exp_le_exp.2 term)
    (Real.exp_pos _).le ((tr_nonneg (posDef_B (hS σ) I).posSemidef).trans above))

theorem exists_minimizesΨ (hα : ∀ I, 0 < α I) (h₀ : IsBlockwise P S₀) : ∃ S, MinimizesΨ P α S₀ S := by
  choose M hM using exists_bound_of_Ψ_le (𝔽 := 𝔽) (E := E) (k := k) hα (Ψ α S₀)
  -- The allowed choices that are at least as good as `S₀` lie in a compact set.
  let s : Set (E → Finset (Fin q) → Mat 𝔽 k) :=
    (Set.univ.pi fun _ => Set.univ.pi fun I => {A | A.PosSemidef ∧ tr A ≤ M I}) ∩
      {S | (∀ I σ τ, P I σ τ → S σ I = S τ I) ∧ ∀ σ I, #I ≤ 1 → S σ I = S₀ σ I}
  have allowed (S) (h : S ∈ s) : IsAllowed P S₀ S := ⟨⟨fun σ I => (h.1 σ trivial I trivial).1, h.2.1⟩, h.2.2⟩
  have mem (S) (h : IsAllowed P S₀ S) (le : Ψ α S ≤ Ψ α S₀) : S ∈ s :=
    ⟨fun σ _ I _ => ⟨h.posSemidef σ I, hM I S h.posSemidef le σ⟩, h.const, h.given⟩
  have compact : IsCompact s := by
    refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun I => isCompact_posSemidef_tr_le (M I)).inter_right ?_
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine .inter ?_ ?_ <;> (repeat refine isClosed_iInter fun _ => ?_) <;> exact isClosed_eq (by fun_prop) (by fun_prop)
  have continuous : ContinuousOn (Ψ α) s := by
    unfold Ψ
    simp only [Fintype.expect_eq_sum_div_card]
    refine continuousOn_finsetSum _ fun I _ => ((continuousOn_finsetSum _ fun σ _ => .sub ?_ ?_).div_const _).const_mul _
    · exact continuousOn_logDet (by unfold T B; fun_prop) fun S h => posDef_T ((allowed S h).posSemidef σ) I
    · exact continuousOn_logDet (by unfold B; fun_prop) fun S h => posDef_B ((allowed S h).posSemidef σ) I
  have start := mem S₀ ⟨h₀, fun _ _ _ => rfl⟩ le_rfl
  obtain ⟨S, hS, min⟩ := compact.exists_isMinOn ⟨S₀, start⟩ continuous
  rw [isMinOn_iff] at min
  exact ⟨S, allowed S hS, fun S' h => (le_total (Ψ α S') (Ψ α S₀)).elim (fun le => min _ (mem S' h le)) (min _ start).trans⟩

/-! ## The first-order conditions -/

/-- Move the matrix of `K` by `t • Z`. -/
def move (S : E → Finset (Fin q) → Mat 𝔽 k) (K : Finset (Fin q)) (Z : E → Mat 𝔽 k) (t : ℝ) (σ : E) (L : Finset (Fin q)) :
    Mat 𝔽 k := S σ L + t • if L = K then Z σ else 0

/-- The matrix of `K` occurs in `T K`, and in both `B I` and `T I` for each `I` below `K`. -/
theorem hasDerivAt_Ψ (hS : ∀ σ I, (S σ I).PosSemidef) (K : Finset (Fin q)) {Z : E → Mat 𝔽 k} (hZ : ∀ σ, (Z σ).IsHermitian) :
    HasDerivAt (fun t => Ψ α (move S K Z t))
      (α K * (𝔼 σ, tr ((T (S σ) K)⁻¹ * Z σ)) - ∑ I with I ⊂ K, α I * 𝔼 σ, tr (Y (S σ) I * Z σ)) 0 := by
  have term (I σ) : HasDerivAt (fun t => logDet (T (move S K Z t σ) I) - logDet (B (move S K Z t σ) I))
      ((if I = K then tr ((T (S σ) I)⁻¹ * Z σ) else 0) - if I ⊂ K then tr (Y (S σ) I * Z σ) else 0) 0 := by
    have moved (s : Finset _) (t) : 1 + ∑ L ∈ s, move S K Z t σ L = 1 + ∑ L ∈ s, S σ L + t • if K ∈ s then Z σ else 0 := by
      simp only [move, sum_add_distrib, ← smul_sum, sum_ite_eq', add_assoc]
    have herm (p : Prop) [Decidable p] : (if p then Z σ else 0).IsHermitian := by split_ifs; exacts [hZ σ, isHermitian_zero]
    refine (((hasDerivAt_logDet (posDef_T (hS σ) I) (herm (I ⊆ K))).fun_sub
      (hasDerivAt_logDet (posDef_B (hS σ) I) (herm (I ⊂ K)))).congr_fun fun t => ?_).congr_deriv ?_
    · simp only [T_eq, B, moved, mem_filter, mem_univ, true_and]
    · by_cases e : I = K
      · simp [e, Finset.ssubset_iff_subset_ne]
      · by_cases le : I ⊆ K <;> simp [e, le, Finset.ssubset_iff_subset_ne, Y, sub_mul, tr_sub]
  simp only [Ψ, Fintype.expect_eq_sum_div_card]
  refine (HasDerivAt.fun_sum fun I _ => ((HasDerivAt.fun_sum fun σ _ => term I σ).div_const _).const_mul (α I)).congr_deriv ?_
  simp [sum_sub_distrib, sub_div, mul_sub, ite_div, sum_filter]

theorem MinimizesΨ.first_order (h : MinimizesΨ P α S₀ S) {K : Finset (Fin q)} (hK : 2 ≤ #K) {Z : E → Mat 𝔽 k}
    (hZ : ∀ σ, (Z σ).IsHermitian) (cZ : ConstOnBlocks (P K) Z)
    (stays : ∀ σ, ∀ t ∈ Set.Ioo (0 : ℝ) 1, (S σ K + t • Z σ).PosSemidef) :
    ∑ I with I ⊂ K, α I * 𝔼 σ, tr (Y (S σ) I * Z σ) ≤ α K * 𝔼 σ, tr ((T (S σ) K)⁻¹ * Z σ) := by
  refine sub_nonneg.1 ((hasDerivAt_Ψ h.posSemidef K hZ).nonneg_of_eventually_ge ?_)
  filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ))] with t ht
  rw [show move S K Z 0 = S by funext σ L; simp [move]]
  refine h.le _ ⟨⟨fun σ L => ?_, fun L σ τ e => ?_⟩, fun σ L hL => ?_⟩
  · by_cases e : L = K
    · simpa [move, e] using stays σ t ht
    · simpa [move, e] using h.posSemidef σ L
  · exact congrArg₂ (· + t • ·) (h.const L e) (ite_congr rfl (fun hL => cZ (hL ▸ e)) fun _ => rfl)
  · have ne : L ≠ K := by rintro rfl; omega
    simpa [move, ne] using h.given σ L hL

end RealLDC
