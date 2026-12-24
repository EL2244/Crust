import CliqueToHypergraph.Forgery.Rows
import CliqueToHypergraph.Signs.Correlation

/-!
# The ideal table (Lemma 5.3)

In the ideal table the entries outside the clique are fair signs. Fix the weighted rows. An entry inside the clique then
depends only on its own product of rows, and these products are pairwise independent. So the entries inside are
uncorrelated, with one common bias. That bias depends on the weighted rows, but it is close to the response of the
score.
-/

noncomputable section

namespace CliqueToHypergraph.Forgery

open Finset

variable {A : Type} [Fintype A] {t n : ℕ}

/-- The mean of an entry of the table, given the weighted rows `ξ` and the entry's product of rows `w`. -/
def entryMean (α : ℝ) (YB : Fin t → Finset (Fin n)) (φ : (Fin t × A → Bool) → ℝ) (ξ : Fin t × A → Fin n → ℝ)
    (w : Fin t → Fin n → ℝ) : ℝ :=
  (signs fun u => tunedMean α YB w u (ξ u)).ex φ

/-- The common bias of the entries inside the clique, given the weighted rows. -/
def bias (α : ℝ) (YB : Fin t → Finset (Fin n)) (φ : (Fin t × A → Bool) → ℝ) (ξ : Fin t × A → Fin n → ℝ) : ℝ :=
  (cliqueRows YB).ex (entryMean α YB φ ξ)

variable {α : ℝ} {YA : Finset A} {YB : Fin t → Finset (Fin n)} {φ : (Fin t × A → Bool) → ℝ}
  (bounds : ForgeryBounds α YA YB)
include bounds

/-- The signs of an entry inside the clique lean by exactly `α³` on the clique. -/
theorem ex_tunedMean {w : Fin t → Fin n → ℝ} (hw : w ∈ (cliqueRows YB).support) (u : Fin t × A)
    [Decidable (u.2 ∈ YA)] :
    (weightedRow (forced YA YB u)).ex (tunedMean α YB w u) = if u.2 ∈ YA then α ^ 3 else 0 := by
  have hw := isRow_of_mem_cliqueRows hw u.1
  obtain ⟨pos, le⟩ := lean_bounds bounds u.1
  refine (Law.ex_const_mul _ _ _).trans ?_
  unfold forced
  split_ifs
  · rw [ex_rowMean hw, tuning_card, div_mul_cancel₀ _ (pos.trans_le le).ne']
  · rw [ex_rowMean ⟨hw.sign, by simp⟩, lean_empty, mul_zero]

theorem ex_bias : (weightedRows YA YB).ex (bias α YB φ) = response (α ^ 3) (·.2 ∈ YA) φ := by
  classical
  refine (Law.ex_comm _ _ _).trans ((Law.ex_congr_support _ fun w hw => ?_).trans (Law.ex_const _ _))
  rw [response, planted_eq, ← funext fun u => ex_tunedMean bounds hw u,
    ← pi_bind_signs _ fun u ξ _ => (abs_tunedMean_le bounds w u ξ).trans (by norm_num)]
  rfl

/-- Entries whose products are nearly orthogonal are nearly uncorrelated. -/
theorem ex_entryMean_mul_le (hφ : ∀ y, |φ y| ≤ 1) {w w' : Fin t → Fin n → ℝ} (hw : w ∈ (cliqueRows YB).support)
    (hw' : w' ∈ (cliqueRows YB).support) :
    ((weightedRows YA YB).ex fun ξ => entryMean α YB φ ξ w * entryMean α YB φ ξ w') ≤ response (α ^ 3) (·.2 ∈ YA) φ ^ 2
      + 2 * ((∑ i, |∑ q, w i q * w' i q| + 2 * √n) / n + Real.exp (-1 / α)) := by
  classical
  have bounded (w u ξ) : |tunedMean (A := A) α YB w u ξ| ≤ 1 := (abs_tunedMean_le bounds w u ξ).trans (by norm_num)
  have isRow {w} (hw : w ∈ (cliqueRows YB).support) (u : Fin t × A) : IsRow (forced YA YB u) (w u.1) := by
    unfold forced
    split_ifs
    exacts [isRow_of_mem_cliqueRows hw _, ⟨(isRow_of_mem_cliqueRows hw _).sign, by simp⟩]
  have nonneg : 0 ≤ ∑ i, |∑ q, w i q * w' i q| := sum_nonneg fun _ _ => abs_nonneg _
  rw [response, planted_eq]
  refine ex_signs_mul_ex_signs_le _ _ _ hφ (bounded w) (bounded w') (fun u => ex_tunedMean bounds hw u)
    (fun u => ex_tunedMean bounds hw' u) (fun u => ?_) (by positivity) fun u => ?_
  · rw [← ex_tunedMean bounds hw u]
    exact Law.abs_ex_le_const _ (abs_tunedMean_le bounds w u)
  unfold tunedMean
  rw [covariance_const_mul, abs_mul, abs_pow]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_tuning_le bounds _))).trans <|
    (abs_covariance_rowMean_le bounds.pos bounds.small (size_pos bounds) (card_forced_le bounds u) (isRow hw u)
      (isRow hw' u)).trans ?_
  gcongr
  exact single_le_sum (f := fun i => |∑ q, w i q * w' i q|) (fun _ _ => abs_nonneg _) (mem_univ u.1)

theorem variance_bias_le (hφ : ∀ y, |φ y| ≤ 1) :
    (weightedRows YA YB).variance (bias α YB φ) ≤ 10 * (t / √n + Real.exp (-1 / α)) := by
  have root : 0 < √n := Real.sqrt_pos.2 (Nat.cast_pos.2 (size_pos bounds))
  have square (ξ) : bias α YB φ ξ ^ 2 = (cliqueRows YB).ex fun w => (cliqueRows YB).ex fun w' =>
      entryMean α YB φ ξ w * entryMean α YB φ ξ w' := by
    simp only [Law.ex_const_mul, Law.ex_mul_const, bias, pow_two]
  rw [Law.variance_eq, ex_bias bounds, sub_le_iff_le_add', Law.ex_congr _ square, Law.ex_comm]
  refine Law.ex_le_const_support _ fun w hw => ?_
  rw [Law.ex_comm]
  refine (Law.ex_mono_support _ fun w' hw' => ex_entryMean_mul_le bounds hφ hw hw').trans ?_
  have overlap (i : Fin t) : ((cliqueRows YB).ex fun w' => |∑ q, w i q * w' i q|) ≤ 3 * √n :=
    (Law.ex_pi_apply (fun i => cliqueRow (YB i)) i fun z => |∑ q, w i q * z q|).trans_le
      (ex_abs_inner_le (bounds.sparse i) (isRow_of_mem_cliqueRows hw i).sign)
  have total : (∑ i, ((cliqueRows YB).ex fun w' => |∑ q, w i q * w' i q|) + 2 * √n) / n ≤ 5 * (t / √n) :=
    calc _ ≤ 5 * t * √n / (√n * √n) := by
          have := sum_le_sum (s := univ) fun i _ => overlap i
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
          rw [Real.mul_self_sqrt n.cast_nonneg]
          refine div_le_div_of_nonneg_right ?_ n.cast_nonneg
          linarith [mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 bounds.parts) root.le]
      _ = _ := by field_simp
  simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_div_const, Law.ex_sum]
  linarith [Real.exp_pos (-1 / α)]

/-- **The ideal table.** If the score responds to the clique, then whatever succeeds on all tables that are pairwise
biased succeeds on the ideal table. -/
theorem le_ex_ideal {C E : Type} [Fintype C] [Fintype E] {verts : E → Finset C} (distinct : Function.Injective verts)
    (nonempty : ∀ J, (verts J).Nonempty) {YC : Finset C} {μ₀ p : ℝ} (pos : 0 < μ₀)
    (noticeable : 10000 * (t / √n + Real.exp (-1 / α)) ≤ μ₀ ^ 2) (hφ : ∀ y, |φ y| ≤ 1)
    (responds : 2 * μ₀ ≤ response (α ^ 3) (·.2 ∈ YA) φ) {win : (E → Bool) → ℝ} (win0 : ∀ x, 0 ≤ win x)
    (win1 : ∀ x, win x ≤ 1)
    (robust : ∀ μ means, μ₀ ≤ μ → PairwiseBiased (verts · ⊆ YC) μ means → p ≤ (means.bind signs).ex win) :
    p - 0.001 ≤ ((crossEdges YC YB).bind fun cb => scoredTable (rows α verts YA YB cb) φ (verts · ⊆ YC)).ex win := by
  classical
  let means (ξ : Fin t × A → Fin n → ℝ) : Law (E → ℝ) :=
    (crossEdges YC YB).map fun cb J => if verts J ⊆ YC then entryMean α YB φ ξ (products cb (verts J)) else 0
  have pairwise (ξ) : PairwiseBiased (verts · ⊆ YC) (bias α YB φ ξ) (means ξ) := by
    refine ⟨fun m hm J => ?_, fun m hm J outside => ?_, fun J inside => ?_, fun J J' inside inside' ne => ?_⟩
    · obtain ⟨cb, -, rfl⟩ := Law.mem_support_map.1 hm
      dsimp only
      split_ifs
      exacts [Law.abs_ex_le_const _ hφ, by simp]
    · obtain ⟨cb, -, rfl⟩ := Law.mem_support_map.1 hm
      exact ite_eq_right outside
    · simp only [means, Law.ex_map, ite_eq_left inside]
      exact ex_products (nonempty J) inside _
    · simp only [means, Law.ex_map, ite_eq_left inside, ite_eq_left inside']
      exact ex_products_mul (distinct.ne ne) (nonempty J) (nonempty J') inside inside' _
  have mixture : ((crossEdges YC YB).bind fun cb => scoredTable (rows α verts YA YB cb) φ (verts · ⊆ YC)).ex win
      = (weightedRows YA YB).ex fun ξ => ((means ξ).bind signs).ex win := by
    simp only [scoredTable, pi_rows, Law.ex_bind, Law.ex_map, means]
    exact (Law.ex_comm _ _ _).trans <| Law.ex_congr _ fun ξ => Law.ex_congr _ fun cb =>
      congrArg (fun m => (signs m).ex win) (funext fun J => by split_ifs <;> rfl)
  have rarely_weak : ((weightedRows YA YB).pr fun ξ => bias α YB φ ξ ≤ (weightedRows YA YB).ex (bias α YB φ) - μ₀)
      ≤ 0.001 :=
    (Law.chebyshev_lower _ _ pos).trans ((div_le_iff₀ (by positivity)).2 (by linarith [variance_bias_le bounds hφ]))
  rw [← ex_bias bounds] at responds
  obtain ⟨ξ₀, strong⟩ := (weightedRows YA YB).exists_ex_le (bias α YB φ)
  have hp : p ≤ 1 := (robust _ _ (by linarith) (pairwise ξ₀)).trans (Law.ex_le_const _ win1)
  have loss := (weightedRows YA YB).ex_le_add_pr (φ := fun ξ => p - ((means ξ).bind signs).ex win)
    (bad := fun ξ => bias α YB φ ξ ≤ (weightedRows YA YB).ex (bias α YB φ) - μ₀) le_rfl
    (fun ξ => (sub_le_self _ (Law.ex_nonneg _ _ win0)).trans hp)
    fun ξ strong => sub_nonpos.2 (robust _ _ (by linarith [not_le.1 strong]) (pairwise ξ))
  rw [Law.ex_sub, Law.ex_const] at loss
  linarith

end CliqueToHypergraph.Forgery
