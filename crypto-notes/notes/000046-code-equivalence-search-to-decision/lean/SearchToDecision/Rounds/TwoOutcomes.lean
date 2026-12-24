import SearchToDecision.RareSets.OneThreshold
import SearchToDecision.RareSets.Spreading
import SearchToDecision.FirstInvariant.Mixing

/-!
# Two outcomes of noise stability (Lemma 11.6)

A threshold of a noise-stable invariant is the indicator of a stable set. If the set is only moderately rare, its indicator
has a large norm. If it is very rare, uniformity fails near it, and column operations reach the points of failure from many
more codes.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter RareSets
open Fintype (card)

variable (F : Type) [Field F] [Fintype F] [Bits F] (A : ℕ)

/-- A very rare stable set `σ`, which has mixed after `n` column operations, gives many points where uniformity fails. -/
theorem oftenNotUniform_of_rare (hq : 4 ≤ card F) (a : ℕ) : ∃ c : ℕ, ∀ᶠ K : ℕ in atTop,
    ∀ (X : Setting F) (σ : X.Mat → ℝ) (B : Finset X.Col) (H n : ℕ) (s μ : ℝ), 1 ≤ s → X.Invariant σ B s → B.card ≤ H →
      (∀ Y, 0 ≤ σ Y) → 𝔼 Y, σ Y ≤ μ → (1 / K) ^ a ≤ μ → μ ≤ ((1 / K) ^ 3) ^ 52 → 1 / K * μ ≤ Var (T 7 σ) → n * a * 8 ≤ K →
      Var (columnMean^[n] σ) ≤ 1 / K * μ / 4 * μ ^ 2 → X.OftenNotUniform H ((K ^ 3 : ℕ) ^ c * (s + n)) 58 c (K ^ 3) := by
  obtain ⟨c, of_boundary⟩ := oftenNotUniform_of_boundary F hq (7 + a)
  obtain ⟨W₀, of_boundary⟩ := eventually_atTop.1 of_boundary
  refine ⟨c, ?_⟩
  filter_upwards [eventually_ge_atTop W₀, eventually_ge_atTop (2 ^ 20)]
  intro K hK K_large X σ B H n s μ hs hσ few nonneg mean μ_ge μ_le stable short mixed
  have ε_le : (1 / K : ℝ) ≤ 1 / 2 ^ 20 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast K_large)
  have K_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have ε_pos := one_div_pos.2 K_pos
  replace short : n * a * (1 / K : ℝ) ≤ 1 / 8 := by
    rw [mul_one_div, div_le_div_iff₀ K_pos (by norm_num), one_mul]
    exact_mod_cast short
  replace of_boundary := of_boundary (K ^ 3) (hK.trans (Nat.le_self_pow (by decide) K)) X
  rw [show (1 / (K ^ 3 : ℕ) : ℝ) = (1 / K) ^ 3 by rw [Nat.cast_pow, one_div_pow]] at of_boundary
  generalize (1 / K : ℝ) = ε at *
  have ε_le_one : ε ≤ 1 := by linarith only [ε_le]
  have w_le_ε : ε ^ 3 ≤ ε := pow_le_of_le_one ε_pos.le ε_le_one (by decide)
  have w_pos : 0 < ε ^ 3 := by positivity
  have w_le := w_le_ε.trans ε_le
  have μ_pos : 0 < μ := lt_of_lt_of_le (by positivity) μ_ge
  -- Below the level `h = μ / w⁵¹`, where `w = ε³`, the averaged set counts as lost.
  obtain ⟨h, h_pos, h_eq⟩ : ∃ h, 0 < h ∧ (ε ^ 3) ^ 51 * h = μ :=
    ⟨μ / (ε ^ 3) ^ 51, by positivity, mul_div_cancel₀ _ (by positivity)⟩
  have h_le : h ≤ ε ^ 3 := le_of_mul_le_mul_left (by rwa [h_eq, ← pow_succ]) (pow_pos w_pos 51)
  have h_ge : 2 * μ ≤ h := by
    grw [← h_eq, pow_le_of_le_one (n := 51) w_pos.le (w_le_ε.trans ε_le_one) (by decide), w_le]
    linarith only [h_pos]
  have near : 4 * ε ^ 3 ≤ ε ^ 2 := by nlinarith only [ε_le, sq_nonneg ε]
  have returns : Var (T 7 σ) ≤ 𝔼 x, σ x * T 14 σ x := by
    rw [T_add 7 7, mean_mul_T]
    simpa only [sq] using Law.variance_le_ex_sq (unif _) (T 7 σ)
  obtain ⟨i, hi, κ, κ_ge, κ_le, many⟩ := exists_boundary nonneg
    (fun i x => (abs_le.1 ((hσ.iterate_columnMean i).abs_le x)).2) mean
    (stable.trans returns) μ_pos ε_le_one h_ge (by linarith only [h_le, near, pow_le_of_le_one ε_pos.le ε_le_one two_ne_zero])
    (by linarith only [μ_ge, h_ge, μ_pos]) short mixed
  have hu := hσ.iterate_columnMean i
  have κ_pos := h_pos.trans_le κ_ge
  have small : (ε ^ 3) ^ a ≤ μ := by grw [w_le_ε, μ_ge]
  generalize ε ^ 3 = w at *
  -- By Markov's inequality, the set where the average reaches `κ` has measure below `ς = 3μ/κ`.
  have ς_eq : κ * (3 * μ / κ) = 3 * μ := mul_div_cancel₀ _ κ_pos.ne'
  exact of_boundary _ B H _ (3 * μ / κ) κ h (le_add_of_le_of_nonneg hs n.cast_nonneg) (hu.mono (by gcongr)) few
    { w_pos, w_le
      nonneg := iterate_columnMean_nonneg nonneg i
      bounded := hu.abs_le
      ς_pos := by positivity
      ς_le :=
        calc 3 * μ / κ ≤ 3 * (w ^ 51 * κ) / κ := by grw [← h_eq, κ_ge]
          _ = 3 * w * w ^ 50 := by field_simp
          _ ≤ w ^ 50 := mul_le_of_le_one_left (by positivity) (by linarith only [w_le])
      δ_pos := by positivity
      δ_le_h := by linarith only [small, h_ge, pow_le_pow_of_le_one w_pos.le (w_le_ε.trans ε_le_one) (Nat.le_add_left a 7)]
      δ_le_ς := by
        grw [pow_add, small, κ_le]
        gcongr
        linarith only [μ_pos]
      h_le := κ_ge
      ratio := by linarith only [ς_eq, h_eq, μ_pos]
      mean := by rw [mean_iterate_columnMean]; linarith only [mean, ς_eq]
      stable := le_trans (le_of_mul_le_mul_left (le_of_eq_of_le (by linear_combination w / 3 * ς_eq) many.le) κ_pos)
        (Law.pr_mono _ fun _ => near.trans) }

variable {F} in
theorem Setting.OftenNotUniform.of_pow {X : Setting F} {H p c r e ω : ℕ} {s s' : ℝ} (often : X.OftenNotUniform H s p c (r ^ e))
    (hr : 0 < r) (hω : e * c ≤ ω) (hs : s ≤ s') : X.OftenNotUniform H s' (e * p) ω r := by
  obtain ⟨f, B, m, hf, few, width, often⟩ := often
  simp only [Nat.cast_pow, ← pow_mul] at width often
  have finer : (1 / r ^ ω : ℝ) ≤ 1 / r ^ (e * c) := one_div_pow_le_one_div_pow_of_le (Nat.one_le_cast.2 hr) hω
  refine ⟨f, B, m, hf.mono hs, few, width.trans (Nat.pow_le_pow_right hr hω), often.trans (Law.pr_mono _ fun Y many => ?_)⟩
  exact (finer.trans many).trans (Law.pr_mono _ fun v fails holds => fails (uniformAt_mono holds (by positivity) finer))

/-- **Lemma 11.6.** The exponent `p` does not depend on `D`. -/
theorem two_outcomes (hq : 4 ≤ card F) : ∃ p : ℕ, ∀ D : ℕ, ∃ ω : ℕ, ∀ᶠ X in large F A, ∀ H r : ℕ, ω ≤ r → r ≤ X.N →
    X.NoiseStable H X.s D (r ^ 2) → X.LargeNorm H (r ^ ω * X.s) p r ∨ X.OftenNotUniform H (r ^ ω * X.s) p ω r := by
  have grows (a d : ℕ) (d_pos : 0 < d) : ∀ᶠ r : ℕ in atTop, 8 * r ^ a ≤ 2 ^ (r / d) := by growth
  refine ⟨32 * 3 * 58, fun D => ?_⟩
  obtain ⟨d, d_pos, mixes⟩ := columnMean_mixes F A
  obtain ⟨c₁, one_threshold⟩ := exists_stable_threshold F D
  obtain ⟨c₂, of_rare⟩ := oftenNotUniform_of_rare F hq (4 * D)
  obtain ⟨r₀, from_r₀⟩ := eventually_atTop.1 (of_rare.and (one_threshold.and (grows (32 + 4 * D * 3) d d_pos)))
  obtain ⟨ω, hω⟩ : ∃ ω, 32 * 3 * c₂ + (c₁ + 2) + r₀ + 32 * D ≤ ω := ⟨_, le_rfl⟩
  refine ⟨ω, ?_⟩
  filter_upwards [mixes, large_one_le_s F A] with X mixes hs H r r_ge r_le stable
  have r_large : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
  have r_one : (1 : ℝ) ≤ r := one_le_two.trans r_large
  have antitone {a b : ℕ} (le : a ≤ b) : (1 / r : ℝ) ^ b ≤ (1 / r) ^ a :=
    pow_le_pow_of_le_one (by positivity) (div_le_self zero_le_one r_one) le
  obtain ⟨-, one_threshold, grows⟩ := from_r₀ r (by omega)
  obtain ⟨σ, B, μ, hσ, few, nonneg, mean, μ_ge, keeps⟩ := one_threshold X H X.s hs stable
  rcases le_total ((((1 / r : ℝ) ^ 32) ^ 3) ^ 52) μ with moderate | rare
  · -- The set is only moderately rare.
    refine .inl ⟨σ, B, hσ.mono (by gcongr; omega), few, ?_⟩
    grw [← keeps, ← moderate, ← pow_mul, ← pow_mul, ← pow_add, ← one_div_pow]
    exact antitone (by decide)
  -- The set is very rare. It has mixed after at most `r` column operations.
  have steps : d * (r / d) ≤ r := Nat.mul_div_le r d
  have square : r * r ≤ r ^ 32 := (sq r).ge.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have of_rare := (from_r₀ (r ^ 32) (le_trans (by omega) (Nat.le_self_pow (by decide) r))).1 X σ B H (d * (r / d)) _ μ
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ r_one) hs) hσ few nonneg mean
  rw [show (1 / (r ^ 32 : ℕ) : ℝ) = (1 / r) ^ 32 by rw [Nat.cast_pow, one_div_pow], ← pow_mul r] at of_rare
  refine .inr <| (of_rare (le_trans (by rw [← pow_mul]; exact antitone (by omega)) μ_ge) rare keeps
    ((mul_assoc ..).trans_le ((Nat.mul_le_mul steps (by omega)).trans square))
    ((mixes σ B _ hσ _ (steps.trans r_le)).trans ?mixed)).of_pow (by omega) (by omega) ?cost
  case mixed =>
    have grows : (8 * r ^ (32 + 4 * D * 3) : ℝ) ≤ 2 ^ (r / d) := by exact_mod_cast grows
    calc (2 / 2 ^ (r / d) : ℝ) ≤ 2 / (8 * r ^ (32 + 4 * D * 3)) := by gcongr
      _ = (1 / r) ^ 32 / 4 * ((1 / r) ^ (4 * D)) ^ 3 := by ring
      _ ≤ (1 / r) ^ 32 / 4 * μ ^ 3 := by gcongr
      _ = _ := by ring
  case cost =>
    have one_le : 1 ≤ r ^ c₁ * X.s := one_le_mul_of_one_le_of_one_le (one_le_pow₀ r_one) hs
    have sum_le : r ^ c₁ * X.s + r ≤ 2 * r * (r ^ c₁ * X.s) := by nlinarith only [one_le, r_one]
    grw [Nat.cast_pow, ← pow_mul, steps, sum_le, r_large]
    calc _ = (r : ℝ) ^ (32 * 3 * c₂ + (c₁ + 2)) * X.s := by ring
      _ ≤ _ := by gcongr; omega

end SearchToDecision
