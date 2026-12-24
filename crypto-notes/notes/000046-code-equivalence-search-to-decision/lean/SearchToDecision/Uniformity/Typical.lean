import SearchToDecision.Uniformity.Separating

/-!
# A quarter of the codes have separating frequencies

By symmetry, the weights of agreement of all triples have the same distribution. If they are concentrated, Markov's inequality
shows that at many codes nearly all triples have about the same weight, which is what `Uniformity/Separating` needs.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix
open Fintype (card)
open Cancellation (Step)

variable {F ρ ι : Type} [Field F] [Fintype F] [Bits F] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι] {M : Machine F}
  {Φ : Matrix ρ ι F → Step F ρ ι → ℝ} {s : ℝ} {i₀ j₀ : ι}

namespace Machine.Correlogram

theorem pr_agreeWeight (hΦ : M.Correlogram Φ s) (distinct : i₀ ≠ j₀) {i j : ι} (ne : i ≠ j) (c : Fˣ) (P : ℝ → Prop) :
    ℙ[Y, P (agreeWeight Φ ((i, j), c) Y)] = ℙ[Y, P (agreeWeight Φ ((i₀, j₀), 1) Y)] := by
  obtain ⟨π, rfl, rfl⟩ := MulAction.is_two_pretransitive_iff.1 (Equiv.Perm.isMultiplyPretransitive ι 2) distinct ne
  let g : MonomialMap F ι := ⟨π, fun x => if x = i₀ then c else 1⟩
  have same (Y : Matrix ρ ι F) : agreeWeight Φ ((i₀, j₀), 1) (Y * g.matrix) = agreeWeight Φ ((π • i₀, π • j₀), c) Y := by
    simpa [g, distinct.symm] using hΦ.agreeWeight_monomial isUnit_one g Y i₀ j₀ 1
  simp only [← same]
  exact pr_unif_comp (Law.ext' (mean_mul_unit g.isUnit_matrix)) fun Y => P (agreeWeight Φ ((i₀, j₀), 1) Y)

variable [DecidableEq F]

theorem mean_lowPart_le (hΦ : M.Correlogram Φ s) (g : ℕ) :
    𝔼 Y, lowPart g (Φ Y) ≤ lowWeightCount F ι g * (card F / (card F : ℝ) ^ card ρ) := by
  classical
  have le_one (Y b) : ‖fourier (Φ Y) b‖ ≤ 1 :=
    (Finset.single_le_sum (fun b _ => norm_nonneg (fourier (Φ Y) b)) (Finset.mem_univ b)).trans (hΦ.total Y)
  have each (w : ι → F) (nonzero : w ≠ 0) : 𝔼 Y, fourierWeight (Φ Y) (0, w) ≤ card F / (card F : ℝ) ^ card ρ :=
    (Law.ex_mono _ fun Y => pow_le_of_le_one (norm_nonneg _) (le_one Y _) two_ne_zero).trans (hΦ.negligible w nonzero)
  simp only [lowPart, weightWhere_eq, Law.ex_sum]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single 0 fun u nonzero => by simp [nonzero], lowWeightCount,
    Nat.card_eq_fintype_card, Fintype.card_subtype, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases low : LowWeight g w
  · by_cases zero : w = 0
    · rw [ite_eq_left low]
      exact le_of_eq_of_le (b := 0) (by simp [zero]) (by positivity)
    · simpa [low, zero] using each w zero
  · simp [low]

/-- Each of the four conditions in `exists_separatingFrequencies` holds for most codes. -/
theorem many_separating [Nonempty ι] (hΦ : M.Correlogram Φ s) (hq : 3 ≤ card F) {g : ℕ} (g_pos : 0 < g) {κ ε z : ℝ}
    (κ_pos : 0 < κ) (ε_pos : 0 < ε) (ε_le : 10 * ε ≤ 1 / g / 2) (long : 1 / card ι ≤ ε / 8) (distinct : i₀ ≠ j₀)
    (variance : ℙ[Y, ε * Var (Φ Y) < 2 * κ] ≤ 1 / 8) (few : lowWeightCount F ι g * (card F / (card F : ℝ) ^ card ρ) ≤ κ / 8)
    (words : ℙ[Y : Matrix ρ ι F, ∃ u ≠ 0, LowWeight g (u ᵥ* Y)] ≤ 1 / 8)
    (concentrated : ℙ[Y, κ < |agreeWeight Φ ((i₀, j₀), 1) Y / 2 - z|] ≤ ε / 8) (r : ℕ) :
    1 / 4 ≤ ℙ[Y, ∃ b : Fin r → Step F ρ ι, SeparatingFrequencies (Φ Y) (κ ^ 2) ((1 - 1 / g / 2 / 2) ^ r + ε) Y b] := by
  have low : ℙ[Y, κ < lowPart g (Φ Y)] ≤ 1 / 8 := (Law.pr_gt_le _ (fun _ => weightWhere_nonneg _ _) κ_pos).trans <|
    (div_le_iff₀ κ_pos).2 ((hΦ.mean_lowPart_le g).trans (by linarith only [few]))
  have atypical : 𝔼 Y, ℙ[x, κ < |agreeWeight Φ x Y / 2 - z|] ≤ 1 / 4 * ε :=
    calc 𝔼 Y, ℙ[x, κ < |agreeWeight Φ x Y / 2 - z|]
        = 𝔼 x, ℙ[Y, κ < |agreeWeight Φ x Y / 2 - z|] := Law.ex_comm ..
      _ ≤ ε / 8 + ℙ[x : (ι × ι) × Fˣ, x.1.2 = x.1.1] := Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one _ _)
          fun x ne => (hΦ.pr_agreeWeight distinct (Ne.symm ne) x.2 fun w => κ < |w / 2 - z|).trans_le concentrated
      _ ≤ 1 / 4 * ε := by
          rw [pr_unif_fst fun x : ι × ι => x.2 = x.1]
          simp only [pr_unif_prod, pr_unif_eq, Law.ex_const]
          linarith only [long]
  have uneven : ℙ[Y, ε < ℙ[x, κ < |agreeWeight Φ x Y / 2 - z|]] ≤ 1 / 4 :=
    (Law.pr_gt_le _ (fun _ => Law.pr_nonneg _ _) ε_pos).trans ((div_le_iff₀ ε_pos).2 atypical)
  have union {E E' : Matrix ρ ι F → Prop} {a b : ℝ} (h : ℙ[Y, E Y] ≤ a) (h' : ℙ[Y, E' Y] ≤ b) : ℙ[Y, E Y ∨ E' Y] ≤ a + b :=
    (Law.pr_or_le _ _ _).trans (add_le_add h h')
  have bad := union (union variance low) (union words uneven)
  refine le_trans ?_ ((sub_le_sub_left bad 1).trans ((Law.pr_not _ _).ge.trans (Law.pr_mono _ fun Y good => ?_)))
  · norm_num
  simp only [not_or, not_lt] at good
  exact exists_separatingFrequencies hq g_pos κ_pos ε_pos ε_le (hΦ.total Y) good.1.1 good.1.2 good.2.1 good.2.2 r

end Machine.Correlogram

end SearchToDecision
