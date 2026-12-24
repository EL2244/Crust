import EKEX.Masks.Core.Frames
import EKEX.Masks.Resampling
import EKEX.Masks.Layers

/-! # A gap that is large over nearly every base is steady

For each base we cut the squared gap off at a quantile and rescale it, so that it has the same mean over all good bases. What
is left of its variance then comes from the frames, which the marked coordinates mix, and from the few bad bases. -/

noncomputable section
namespace EKEX.Masks
open Geometry
variable {p : ℕ} [Modulus p] {I : Type} [Coordinates I] {H : ℕ} {n m B : ℝ}

/-- A variable with a large mean absolute value has a bounded function below its square, with a prescribed mean. -/
theorem exists_minorant (n0 : 0 < n) (n1 : n ≤ 1) (m0 : 0 < m) (D : Law ℝ) :
    ∃ χ : ℝ → ℝ, (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧ (∀ t, m ^ 2 / n * χ t ≤ t ^ 2) ∧ D.ex χ ≤ n ∧
      ((∀ t ∈ D.support, |t| ≤ B) → n * B + m ≤ D.ex (|·|) → D.ex χ = n) := by
  classical
  by_cases large : (∀ t ∈ D.support, |t| ≤ B) ∧ n * B + m ≤ D.ex (|·|)
  swap
  · exact ⟨fun _ => 0, fun _ => by simp, fun t => by simpa using sq_nonneg t, by simpa using n0.le, fun a b => absurd ⟨a, b⟩ large⟩
  obtain ⟨c, reached, above⟩ := exists_quantile D (|·|) n0.le n1
  obtain ⟨t₀, mem⟩ := D.support_nonempty
  have cut : m ≤ D.ex fun t => min |t| |c| := by
    have : D.ex (|·|) ≤ (D.pr fun t => |c| < |t|) * B + D.ex fun t => min |t| |c| := by
      rw [Law.pr_eq, ← Law.ex_mul_const, ← Law.ex_add]
      refine D.ex_mono_support fun t ht => ?_
      split_ifs with high
      · linarith [large.1 t ht, le_min (abs_nonneg t) (abs_nonneg c)]
      · rw [min_eq_left (not_lt.1 high)]; linarith
    linarith [large.2, mul_le_mul_of_nonneg_right above ((abs_nonneg t₀).trans (large.1 t₀ mem))]
  have square : m ^ 2 ≤ D.ex fun t => min |t| |c| ^ 2 := (pow_le_pow_left₀ m0.le cut 2).trans (D.ex_sq_le _)
  have height := mul_sq_le_ex_min_sq reached
  have pos : 0 < D.ex fun t => min |t| |c| ^ 2 := lt_of_lt_of_le (by positivity) square
  have mean : (D.ex fun t => n * min |t| |c| ^ 2 / D.ex fun t => min |t| |c| ^ 2) = n := by
    rw [Law.ex_div_const, Law.ex_const_mul, mul_div_cancel_right₀ _ pos.ne']
  have low (t : ℝ) : 0 ≤ min |t| |c| := le_min (abs_nonneg t) (abs_nonneg c)
  refine ⟨_, fun t => ⟨by positivity, (div_le_one pos).2 (le_trans ?_ height)⟩, fun t => ?_, mean.le, fun _ _ => mean⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (low t) (min_le_right _ _) 2) n0.le
  · calc _ = m ^ 2 / (D.ex fun t => min |t| |c| ^ 2) * min |t| |c| ^ 2 := by field_simp
      _ ≤ 1 * |t| ^ 2 := mul_le_mul ((div_le_one pos).2 square) (pow_le_pow_left₀ (low t) (min_le_left _ _) 2) (sq_nonneg _) zero_le_one
      _ = t ^ 2 := by rw [one_mul, sq_abs]

/-- A uniform regular code can be drawn by drawing its base first. -/
theorem ex_overBase {W : Code p I} (ex : ∃ Y, Regular H W Y) (φ : Code p I → ℝ) :
    ((uniformOn (Regular H W)).ex fun Y => (overBase H W (base W Y)).ex φ) = (uniformOn (Regular H W)).ex φ := by
  rw [← Law.ex_ex_cond (uniformOn (Regular H W)) (base W) fun _ => φ, Law.ex_map]
  exact Law.ex_congr_support _ fun Y mem => by
    rw [cond_uniformOn (P := Regular H W) (E := (base W · = base W Y)) ⟨Y, (mem_support_uniformOn ex).1 mem, rfl⟩, overBase]

/-- **The first half of the argument.** Let the mean absolute gap over the frames be at least `n B + m` for all but a share `ω` of
the bases. Then the gap is steady, with no further coordinates to guess. -/
theorem steady_of_mixes {A : Finset I} {o o' : I} {Δ : Code p I → ℝ} {l ω θ β y : ℝ}
    (even : 2 * H ≤ Fintype.card I) (large : A.card + 65 ≤ H) (mixes : Mixes H (space p A) Δ l) (bound : ∀ Y, |Δ Y| ≤ B)
    (symmetric : ∀ π : Equiv.Perm I, (∀ i ∈ A, π i = i) → π o = o → π o' = o' → ∀ Y, Δ (Y.restrict π) = Δ Y)
    (often : ((uniformOn (Regular H (space p A))).pr fun Y =>
      ((overBase H (space p A) (base (space p A) Y)).ex fun Y => |Δ Y|) < n * B + m) ≤ ω)
    (l0 : 0 ≤ l) (n0 : 0 < n) (n1 : n ≤ 1) (m0 : 0 < m) (common : 1 / 2 ^ 44 ≤ n * (1 - ω - θ)) (hβ : 1 / 2 ^ 100 ≤ β)
    (enough : l + ω * n ≤ 0.99 * β * n * (1 - ω - θ) ^ 2) (loss : y ^ 2 ≤ θ * m ^ 2) :
    ∃ g scale z, Steady H A o o' Δ β y g scale z := by
  classical
  choose χ bounded below atMost exactly using exists_minorant (B := B) n0 n1 m0
  set W := space p A with hW
  let G (X Y : Code p I) : ℝ := χ ((overBase H W X).map Δ) (Δ Y)
  let g (Y : Code p I) : ℝ := average W.dual (G (base W Y)) Y
  let bad (Y : Code p I) : Prop := ((overBase H W (base W Y)).ex fun Y => |Δ Y|) < n * B + m
  have range (Y) : 0 ≤ g Y ∧ g Y ≤ 1 := average_mem (fun _ => bounded _ _) Y
  have room : W.dim + 65 ≤ H := by rwa [hW, dim_space]
  have ex : ∃ Y, Regular H W Y := exists_detects even room
  have close : Close tiny (randomCode p I H) (uniformOn (Regular H W)) := close_detects even room
  -- the mean and the mean square distance from n, over one base
  have each : ∀ Y ∈ (uniformOn (Regular H W)).support, n - n * (if bad Y then 1 else 0) ≤ (overBase H W (base W Y)).ex g ∧
      ((overBase H W (base W Y)).ex fun Y => (g Y - n) ^ 2) ≤ l * n + n ^ 2 * if bad Y then 1 else 0 := fun Y mem => by
    have r := (mem_support_uniformOn ex).1 mem
    have same : ∀ Y' ∈ (overBase H W (base W Y)).support, g Y' = average W.dual (G (base W Y)) Y' := fun Y' mem' => by
      simp only [g, ((mem_support_uniformOn ⟨Y, r, rfl⟩).1 mem').2]
    have low : 0 ≤ (overBase H W (base W Y)).ex (G (base W Y)) := Law.ex_nonneg _ _ fun _ => (bounded _ _).1
    have high : (overBase H W (base W Y)).ex (G (base W Y)) ≤ n := atMost ((overBase H W (base W Y)).map Δ)
    have spread : (overBase H W (base W Y)).variance (average W.dual (G (base W Y))) ≤ l * n :=
      (mixes Y r _).trans (mul_le_mul_of_nonneg_left ((Law.variance_le_ex _ _ fun _ => bounded _ _).trans high) l0)
    rw [Law.ex_congr_support _ same, Law.ex_congr_support _ fun Y' mem' => congrArg (fun t => (t - n) ^ 2) (same Y' mem'),
      Law.ex_sub_const_sq, (stable_overBase H W Y).ex_average]
    split_ifs with isBad
    · exact ⟨by linarith, by nlinarith only [low, high, spread]⟩
    · rw [show (overBase H W (base W Y)).ex (G (base W Y)) = n from exactly ((overBase H W (base W Y)).map Δ) (fun t ht => by
        obtain ⟨Y', -, rfl⟩ := Law.mem_support_map.1 ht; exact bound Y') (not_lt.1 isBad)]
      exact ⟨by linarith, by linarith⟩
  have mean := Law.ex_mono_support _ fun Y mem => (each Y mem).1
  have square := Law.ex_mono_support _ fun Y mem => (each Y mem).2
  rw [ex_overBase ex, Law.ex_sub, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq] at mean
  rw [ex_overBase ex, Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq] at square
  have near := close.abs_ex_sub_le (fun Y => (range Y).1) fun Y => (range Y).2
  have near' := close.abs_ex_sub_le (φ := fun Y => (g Y - n) ^ 2) (fun _ => sq_nonneg _)
    fun Y => by nlinarith only [(range Y).1, (range Y).2, n0, n1]
  rw [sub_sub] at common enough
  obtain ⟨deviation, lower, upper⟩ := chebyshev_numbers (e := n) (by nlinarith only [common, n0]) common hβ le_rfl enough
  have rare : (uniformOn (Regular H W)).pr bad ≤ ω := often
  refine ⟨g, m ^ 2 / n, _, range, fun γ a Y => ?_, fun π fix fo fo' Y => ?_, by positivity, fun Y => ?_, deviation, ?_, ?_⟩
  · simp only [g, base_turn (W := W) a, invariant_average W.dual _ γ a Y]
  · have keeps : (Isom.ofPerm π : Isom p I) • W = W := (fixes_ofPerm fix).smul_of_le le_rfl
    have same : (overBase H W (base W (Y.restrict π))).map Δ = (overBase H W (base W Y)).map Δ := by
      rw [← Isom.ofPerm_smul_code, base_smul keeps, ← overBase_smul keeps, Law.map_map]
      exact Law.map_congr _ (symmetric π fix fo fo')
    refine (averageOn_restrict fix _ Y).trans ?_
    simp only [G, same, symmetric π fix fo fo']
    rfl
  · exact (Law.ex_const_mul _ _ _).symm.trans_le (Law.ex_mono _ fun γ => below _ _)
  · calc y ^ 2 ≤ m ^ 2 / n * (θ * n) := loss.trans_eq (by field_simp)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by linarith [(abs_le.1 near).1, mul_le_mul_of_nonneg_left rare n0.le]) (by positivity)
  · linarith [(randomCode p I H).variance_le_ex_sub_sq g n, (abs_le.1 near').2,
      mul_le_mul_of_nonneg_left rare (sq_nonneg n), show tiny ≤ negligible from div_le_self negligible_pos.le (by norm_num)]

end EKEX.Masks
