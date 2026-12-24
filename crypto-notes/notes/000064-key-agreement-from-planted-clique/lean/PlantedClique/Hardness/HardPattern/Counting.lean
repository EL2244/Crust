import PlantedClique.Basic
import PlantedClique.Hardness.HardPattern.Thinning

/-!
# A pattern that is not hard can be counted (Step 1 of Theorem 10.9)

The estimator works on matrices whose clique has at most `√m / lg² m` points at each node, and we need it for `√m`
points. So we first keep each point with the probability `γ = 1 / (2 lg² m)`, and divide the estimate by `γ ^ (v + 1)`.
-/

noncomputable section

namespace PlantedClique.Pattern

open CliqueToHypergraph Complexity Filter Finset

variable {v m C : ℕ} (H : Pattern v) {γ : ℝ}

/-- The mean error of `F` as an estimate of the signed count, on matrices with the clique `K`. -/
def countError (F : (H.Cell m → Bool) → ℝ) (K : PointSets v m) : ℝ :=
  (H.matrices K).ex fun z => |F z - signedSum H.ends z|

/-! ## Small cliques -/

/-- A pattern that is not hard, in the sense of Definition 10.8, has a test that is correlated with its count. -/
private theorem exists_correlated (easy : ¬H.IsHard C m) :
    ∃ f : (H.Cell m → Bool) → ℝ, Tossable (m ^ C) f ∧ 1 / (m : ℝ) ^ C ≤ |corr f (signedSum H.ends)| := by
  obtain ⟨f, small, correlated⟩ := not_forall₂.1 easy
  -- The definition only arranges the same signs differently.
  let arrange : (H.Cell m → Bool) ≃ (H.edges → Fin m → Fin m → Bool) :=
    { toFun z e i j := z (e, fun d => if d then j else i)
      invFun z q := z q.1 (q.2 false) (q.2 true)
      left_inv z := funext fun q => congrArg (z ⟨q.1, ·⟩) (funext fun d => by cases d <;> rfl)
      right_inv _ := rfl }
  have wires : IsProj arrange := .pi fun _ => .pi fun _ => .pi fun _ => .apply _
  refine ⟨_, .sgn (small.comp_proj wires).localCirc, (not_le.1 correlated).le.trans_eq (congrArg _ ?_)⟩
  rw [← ex_unif_equiv arrange]
  refine Law.ex_congr _ fun z => congrArg _ ?_
  simp only [count, signedSum, placementSum, Fintype.card_fin, ends, apply_ite]
  rfl

/-- So the estimator counts that pattern, if the clique is small enough for Lemma 10.4. -/
private theorem exists_sparse_counter (assumption : PlantedCliqueAssumption) (hv : 1 ≤ v) (C : ℕ) :
    ∀ᶠ m : ℕ in atTop, ¬H.IsHard C m → ∃ g : (H.Cell m → Bool) → ℝ, Tossable (m ^ (C + 1)) g ∧
      ∀ K : PointSets v m, (∀ u, #(K u) ≤ √m / Real.logb 2 m ^ 2) →
        H.countError (fun z => m ^ (C + 2) * g z) K ≤ 1 / (m : ℝ) ^ 2 := by
  obtain ⟨C', estimator⟩ := exists_estimator H.ends (H.exists_ends_eq hv) C 2
  -- We weaken by `m ^ (-δ)`, with `δ` so small that all edges together lose less than a factor `m`.
  obtain ⟨δ, hδ, mild⟩ := exists_pos_mul_lt one_pos (Fintype.card H.edges : ℝ)
  have estimates : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ (-δ) ≤ 1 ∧ 1 / m ≤ ((m : ℝ) ^ (-δ)) ^ Fintype.card H.edges := by
    generalize Fintype.card H.edges = k at mild
    growth
  filter_upwards [estimator, H.faint_scrambled assumption hδ C', estimates] with m estimator faint ⟨weak, strong⟩ easy
  obtain ⟨f, test, correlated⟩ := H.exists_correlated easy
  obtain ⟨g, small, accurate⟩ := estimator f test correlated _ (by positivity) weak strong
  refine ⟨g, small, fun K sparse => accurate (H.matrices K) ?_⟩
  rw [matrices, signs_bind_scrambled _ (by rwa [abs_of_nonneg (by positivity)]) (H.abs_cellsIn_le K)]
  exact faint K sparse

/-! ## Larger cliques -/

/-- A signed count is at most its number of terms. -/
private theorem abs_signedSum_le (pos : 1 ≤ m) (z : H.Cell m → Bool) : |signedSum H.ends z| ≤ (m : ℝ) ^ (v + 1) := by
  rw [signedSum, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (div_le_self (abs_nonneg _) (Real.one_le_sqrt.2 (one_le_pow₀ (Nat.one_le_cast.2 pos)))).trans ?_
  exact (abs_sum_le_sum_abs _ _).trans (by simp [abs_prod])

/-- Whatever the clique, the error of a multiple of a test is at most polynomial. -/
private theorem countError_le (pos : 1 ≤ m) {g : (H.Cell m → Bool) → ℝ} (bounded : ∀ z, |g z| ≤ 1) (K : PointSets v m) :
    H.countError (fun z => m ^ C * g z) K ≤ m ^ C + m ^ (v + 1) := by
  refine Law.ex_le_const _ fun z => ?_
  grw [abs_sub, abs_mul, bounded, H.abs_signedSum_le pos]
  simp

/-- An estimate of the count of the thinned matrices gives an estimate of the whole count. -/
private theorem countError_thinned_le (hv : 1 ≤ v) (low : 0 < γ) (high : γ ≤ 1) (F : (H.Cell m → Bool) → ℝ)
    (K : PointSets v m) : H.countError (fun z => H.thinned γ F z / γ ^ (v + 1)) K
      ≤ ((thinning v m γ).ex fun kept => H.countError F fun u => K u ∩ kept u) / γ ^ (v + 1) := by
  have pos : 0 < γ ^ (v + 1) := pow_pos low _
  have error (z) : |H.thinned γ F z / γ ^ (v + 1) - signedSum H.ends z|
      = |H.thinned γ F z - H.thinned γ (signedSum H.ends) z| / γ ^ (v + 1) := by
    rw [H.thinned_signedSum hv low.le high, div_sub' pos.ne', abs_div, abs_of_pos pos]
  simp only [countError, error, Law.ex_div_const, ← bind_restrict, Law.ex_bind]
  rw [Law.ex_comm (thinning v m γ)]
  gcongr with z
  exact Law.abs_ex_sub_le _ fun kept => Law.abs_ex_sub_le _ fun _ => le_rfl

/-- With overwhelming probability, at most `2 γ √m` points of each set are kept. So an error that is at most `ε` for
such cliques, and is always at most `B`, has a mean of hardly more than `ε`. -/
private theorem ex_thinning_le (low : 0 ≤ γ) (high : γ ≤ 1) {K : PointSets v m} (sizes : ∀ u, #(K u) ≤ √m)
    {error : PointSets v m → ℝ} {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (thin : ∀ K, (∀ u, #(K u) ≤ 2 * (√m * γ)) → error K ≤ ε) (always : ∀ K, error K ≤ B) :
    ((thinning v m γ).ex fun kept => error fun u => K u ∩ kept u) ≤ ε + B * ((v + 1) * Real.exp (-(√m * γ / 3))) := by
  let few (kept : PointSets v m) : Prop := ∀ u, #(K u ∩ kept u) < 2 * (√m * γ)
  have rare : (thinning v m γ).pr (¬few ·) ≤ (v + 1) * Real.exp (-(√m * γ / 3)) := by
    simpa [few] using (thinning v m γ).pr_exists_le_card_mul_const fun u =>
      (subPoisson_thinning low high (K u) u).twice (mul_le_mul_of_nonneg_right (sizes u) low) (by positivity)
  calc _ ≤ ((thinning v m γ).ex fun _ => ε) + B * (thinning v m γ).pr (¬few ·) :=
        ex_le_add_mul_pr (fun kept _ ok => thin _ fun u => (ok u).le) fun kept _ => (sub_le_self _ hε).trans (always _)
    _ ≤ _ := by rw [Law.ex_const]; gcongr

/-- The rate `γ = 1 / (2 lg² m)` leaves sets that are small enough for Lemma 10.4, and costs less than a factor `m`. -/
private theorem exists_rate (v C : ℕ) : ∀ᶠ m : ℕ in atTop, ∃ γ : ℝ, 2 * (√m * γ) = √m / Real.logb 2 m ^ 2 ∧
    0 < γ ∧ γ ≤ 1 ∧ 1 / (m * γ ^ (v + 1)) ≤ 1 ∧
    (1 / (m : ℝ) ^ 2 + (m ^ C + m ^ (v + 1)) * ((v + 1) * Real.exp (-(√m * γ / 3)))) / γ ^ (v + 1) ≤ 1 / m := by
  refine Eventually.mono ?_ fun m h => ⟨1 / (2 * Real.logb 2 m ^ 2), by ring, h⟩
  growth

/-- **Step 1.** If a pattern is not `C`-hard, then a multiple of a test of size `m ^ (C + 2)` gives its count with a
mean error of at most `1 / m`, even on matrices with up to `√m` clique points at each node. -/
theorem exists_counter (assumption : PlantedCliqueAssumption) (hv : 1 ≤ v) (C : ℕ) :
    ∀ᶠ m : ℕ in atTop, ¬H.IsHard C m → ∃ g : (H.Cell m → Bool) → ℝ, Tossable (m ^ (C + 2)) g ∧
      ∀ K : PointSets v m, (∀ u, #(K u) ≤ √m) → H.countError (fun z => m ^ (C + 3) * g z) K ≤ 1 / m := by
  have estimates : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ 4 * m ^ (C + 1) + 2 + 1 ≤ m ^ (C + 2) := by growth
  filter_upwards [H.exists_sparse_counter assumption hv C, exists_rate v (C + 2), estimates]
    with m counter ⟨γ, rate, low, high, scale, errors⟩ ⟨hm, size⟩ easy
  obtain ⟨g, test, accurate⟩ := counter easy
  -- Run `g` on a thinned copy. One more factor `m` in the multiple pays for the division by `γ ^ (v + 1)`.
  refine ⟨fun z => 1 / (m * γ ^ (v + 1)) * H.thinned γ g z, ?_, fun K sizes => ?_⟩
  · have small : Tossable (4 * m ^ (C + 1) + 2) (H.thinned γ g) := .mix _ fun kept => tossable_ex_signs test _ id
    exact (small.const_mul (by rwa [abs_of_nonneg (by positivity)])).mono size
  let F (z : H.Cell m → Bool) : ℝ := m ^ (C + 2) * g z
  calc _ = H.countError (fun z => H.thinned γ F z / γ ^ (v + 1)) K := by
        refine congrArg (H.countError · K) (funext fun z => ?_)
        simp only [thinned, F, Law.ex_const_mul]
        field_simp
        ring
    _ ≤ ((thinning v m γ).ex fun kept => H.countError F fun u => K u ∩ kept u) / γ ^ (v + 1) :=
        H.countError_thinned_le hv low high F K
    _ ≤ 1 / m := by
        grw [ex_thinning_le low.le high sizes (by positivity) (by positivity) (rate ▸ accurate)
          (H.countError_le hm test.bounded), errors]

end PlantedClique.Pattern
