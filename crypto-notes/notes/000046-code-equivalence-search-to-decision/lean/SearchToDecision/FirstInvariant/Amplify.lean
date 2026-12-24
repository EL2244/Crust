import SearchToDecision.FirstInvariant.Mixing
import SearchToDecision.Invariants.Concentrated
import Shared.LinearAlgebra.GrowthTactic

/-!
# Amplifying the variance (Lemma 7.4)

The variance of an invariant may be due to a tiny fraction of the codes. Random column operations spread it over a fraction that
does not depend on the distinguisher's advantage.

Average a function again and again over the `qN²` column operations. While much fewer than one code in `qN²` is atypical, some
typical code has only typical images, so the typical value hardly changes. In the end the function is nearly constant, so its
typical value is its mean. If this held throughout both for `y` and for `y²`, the variance of `y` would be tiny. So somewhere
the atypical codes are not very rare, and a threshold picks them out.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter Matrix
open Fintype (card)

namespace ColumnGap

theorem exists_outside {Ω : Type} {μ : Law Ω} {E E' : Ω → Prop} {a b : ℝ} (ha : μ.pr E ≤ a) (hb : μ.pr E' ≤ b) (lt : a + b < 1) :
    ∃ x, ¬(E x ∨ E' x) :=
  (μ.exists_not_of_pr_lt_one (((μ.pr_or_le E E').trans (add_le_add ha hb)).trans_lt lt)).imp fun _ => And.right

variable {F ρ ι : Type} [Field F] [Fintype F] [Fintype ρ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {f : Matrix ρ ι F → ℝ} {τ γ : ℝ}

/-- One averaging hardly changes the typical value. -/
theorem typical_values_close {τ' z z' : ℝ} (rare : (card (ι × ι × F) + 1) * γ < 1) (before : ℙ[Y, τ < |f Y - z|] ≤ γ)
    (after : ℙ[Y, τ' < |columnMean f Y - z'|] ≤ γ) : |z - z'| ≤ τ + τ' := by
  have images : ℙ[Y : Matrix ρ ι F, ∃ v : ι × ι × F, τ < |f (Y * columnOp v) - z|] ≤ card (ι × ι × F) * γ :=
    Law.pr_exists_le_card_mul_const _ fun v =>
      (mean_mul_unit (isUnit_columnOp v) fun Y => RareSets.ind (τ < |f Y - z|)).trans_le before
  obtain ⟨Y, typical⟩ := exists_outside images after (by linarith)
  push Not at typical
  have close : |columnMean f Y - z| ≤ τ := Law.abs_ex_sub_const_le _ typical.1
  linarith [abs_sub_le z (columnMean f Y) z', abs_sub_comm z (columnMean f Y), typical.2]

/-- If `f` stays concentrated until it is nearly constant, its typical value is close to its mean. -/
theorem concentrated_at_mean (τ_pos : 0 < τ) (rare : (card (ι × ι × F) + 1) * γ < 1) (γ_lt : γ < 1 / 2) {n : ℕ}
    (concentrated : ∀ i ≤ n, Concentrated τ γ (columnMean^[i] f)) (mixed : Var (columnMean^[n] f) ≤ 1 / 2 * τ ^ 2) :
    ℙ[Y, (2 * n + 3) * τ < |f Y - 𝔼 Z, f Z|] ≤ γ := by
  have recenter {f : Matrix ρ ι F → ℝ} {z τ' : ℝ} (h : ℙ[Y, τ < |f Y - z|] ≤ γ) (close : τ + |z - 𝔼 Z, f Z| ≤ τ') :
      ℙ[Y, τ' < |f Y - 𝔼 Z, f Z|] ≤ γ :=
    (Law.pr_mono _ fun Y far => by linarith [abs_sub_le (f Y) z (𝔼 Z, f Z)]).trans h
  induction n generalizing f with
  | zero =>
    obtain ⟨z, hz⟩ : Concentrated τ γ f := concentrated 0 le_rfl
    have near_mean : ℙ[Y, τ ≤ |f Y - 𝔼 Z, f Z|] ≤ 1 / 2 := (Law.chebyshev _ f τ_pos).trans ((div_le_iff₀ (by positivity)).2 mixed)
    obtain ⟨Y, typical⟩ := exists_outside hz near_mean (by linarith)
    push Not at typical
    refine recenter hz ?_
    rw [Nat.cast_zero]
    linarith only [abs_sub_le z (f Y) (𝔼 Z, f Z), abs_sub_comm z (f Y), typical.1, typical.2]
  | succ n ih =>
    obtain ⟨z, hz⟩ : Concentrated τ γ f := concentrated 0 (Nat.zero_le _)
    have close := typical_values_close rare hz (ih (f := columnMean f) (fun i hi => concentrated (i + 1) (by omega)) mixed)
    rw [mean_columnMean] at close
    refine recenter hz ?_
    rw [Nat.cast_succ]
    linarith only [close]

/-- If the variance of `f` is not tiny, then `f` or `f²` ceases to be concentrated before it has mixed. -/
theorem variance_le_of_concentrated (bounded : ∀ Y, |f Y| ≤ 1) (τ_pos : 0 < τ) (rare : (card (ι × ι × F) + 1) * γ < 1)
    (γ_lt : γ < 1 / 2) {n : ℕ} (both : ∀ u, u = f ∨ u = (fun Y => f Y * f Y) →
      (∀ i ≤ n, Concentrated τ γ (columnMean^[i] u)) ∧ Var (columnMean^[n] u) ≤ 1 / 2 * τ ^ 2) :
    Var f ≤ 3 * ((2 * n + 3) * τ) := by
  have first := concentrated_at_mean τ_pos rare γ_lt (both _ (.inl rfl)).1 (both _ (.inl rfl)).2
  have second := concentrated_at_mean τ_pos rare γ_lt (both _ (.inr rfl)).1 (both _ (.inr rfl)).2
  obtain ⟨Y, typical⟩ := exists_outside first second (by linarith)
  push Not at typical
  have squares : |(f Y + 𝔼 Z, f Z) * (f Y - 𝔼 Z, f Z)| ≤ (1 + 1) * ((2 * n + 3) * τ) := by
    grw [abs_mul, abs_add_le, bounded, Law.abs_ex_le_const _ bounded, typical.1]
  have : Var f = (𝔼 Z, f Z * f Z) - (𝔼 Z, f Z) * (𝔼 Z, f Z) := by simp only [Law.variance_eq, sq]
  linarith only [this, le_of_abs_le squares, neg_le_of_abs_le typical.2]

end ColumnGap

variable (F : Type) [Field F] [Fintype F] [Bits F] (A : ℕ)

/-- At most `N` column operations make an invariant constant to the precision `1/(NW)²`, unless `W` is exponentially large. -/
theorem mixes_to_precision : ∃ d : ℕ, ∀ᶠ X in large F A, ∀ W : ℝ, 1 ≤ W → W ^ d ≤ 2 ^ X.N → ∃ n ≤ X.N,
    ∀ (y : X.Mat → ℝ) (B : Finset X.Col) (s : ℝ), X.Invariant y B s →
      Var (columnMean^[n] y) ≤ 1 / 2 * (1 / (X.N * W) ^ 2) ^ 2 := by
  obtain ⟨d, d_pos, mixes⟩ := columnMean_mixes F A
  have grows : ∀ᶠ N : ℕ in atTop, 16 * N ^ 8 ≤ 2 ^ (N / d) := by growth
  refine ⟨8 * (d * 2), ?_⟩
  filter_upwards [mixes, large_length F A grows, large_length F A (eventually_ge_atTop d)] with X mixes grows d_le W hW W_le
  have N_le : X.N ≤ X.N / d * (d * 2) := by nlinarith only [Nat.lt_mul_div_succ X.N d_pos, Nat.div_pos d_le d_pos, d_pos]
  have W_small : W ^ 8 ≤ 2 ^ (X.N / d) := le_of_pow_le_pow_left₀ (n := d * 2) (by omega) (by positivity) <| by
    rw [← pow_mul, ← pow_mul]
    exact W_le.trans (pow_le_pow_right₀ one_le_two N_le)
  have N_small : (16 * X.N ^ 8 : ℝ) ≤ 2 ^ (X.N / d) := mod_cast grows
  have small : 4 * (X.N * W) ^ 4 ≤ 2 ^ (X.N / d) := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <|
    calc (4 * (X.N * W) ^ 4) ^ 2 = 16 * X.N ^ 8 * W ^ 8 := by ring
      _ ≤ (2 ^ (X.N / d)) ^ 2 := by grw [N_small, W_small, sq]
  refine ⟨d * (X.N / d), Nat.mul_div_le .., fun y B s hy => ?_⟩
  grw [mixes y B s hy _ (Nat.mul_div_le ..), ← small]
  exact le_of_eq (by ring)

/-- **Lemma 7.4 (amplifying the variance).** -/
theorem amplify_variance : ∃ d c : ℕ, ∀ᶠ X in large F A, ∀ (y : X.Mat → ℝ) (B : Finset X.Col) (W : ℝ),
    X.Invariant y B X.s → 1 ≤ W → W ^ d ≤ 2 ^ X.N → 1 / W ≤ Var y →
      ∃ z : X.Mat → ℝ, X.Invariant z B ((X.N * W) ^ c * X.s) ∧ 1 / X.N ^ 4 ≤ Var z := by
  obtain ⟨d, mixes⟩ := mixes_to_precision F A
  refine ⟨d, 8, ?_⟩
  filter_upwards [mixes, large_one_le_s F A, large_le_length F A 4000, large_le_length F A (card F)]
    with X mixes hs long q_le y B W hy hW W_le varies
  obtain ⟨n, steps, mixed⟩ := mixes W hW W_le
  have V_ge : X.N ≤ X.N * W := le_mul_of_one_le_right (by positivity) hW
  have V_large := long.trans V_ge
  -- The precision is `τ = 1/(NW)²`, and a fraction `32/N⁴` of the codes may be atypical.
  have τ_pos : 0 < 1 / (X.N * W) ^ 2 := by positivity
  have τ_le : 1 / (X.N * W) ^ 2 ≤ 1 / 4 := by grw [← V_large]; norm_num
  have rare : (card (X.Col × X.Col × F) + 1) * (32 / X.N ^ 4 : ℝ) < 1 :=
    calc _ = (X.N * (X.N * card F) + 1) * (32 / X.N ^ 4 : ℝ) := by simp only [Fintype.card_prod, Nat.cast_mul]
      _ ≤ (X.N * (X.N * X.N) + X.N ^ 3) * (32 / X.N ^ 4) := by gcongr; exact one_le_pow₀ X.one_le_length
      _ = 64 / X.N := by field
      _ < 1 := by grw [← long]; norm_num
  by_contra! none
  -- Then all the averages of an invariant are concentrated, or one of their thresholds would do.
  have concentrated {u : X.Mat → ℝ} (hu : X.Invariant u B (X.s + X.s + 1)) (i) (hi : i ≤ n) :
      Concentrated (1 / (X.N * W) ^ 2) (32 / X.N ^ 4) (columnMean^[i] u) := by
    by_contra spread
    have few : i ≤ X.N * W := by grw [hi, steps]; exact V_ge
    generalize X.N * W = V at *
    have average : X.Invariant (columnMean^[i] u) B (4 * V * X.s) :=
      (hu.iterate_columnMean i).mono (by nlinarith only [few, V_large, hs])
    obtain ⟨a, noticeable⟩ := exists_threshold_variance average.abs_le τ_pos τ_le (by positivity) spread
    have hz := average.threshold (by nlinarith only [V_large, hs]) a τ_pos (by linarith only [τ_le])
    refine (none _ (hz.mono ?_)).not_ge (le_of_eq_of_le (by ring) noticeable)
    calc _ = 4000 * V ^ 7 * X.s := by field
      _ ≤ V ^ 8 * X.s := by grw [V_large, pow_succ' V 7]
  have tiny := ColumnGap.variance_le_of_concentrated hy.abs_le τ_pos rare (by grw [← long]; norm_num) fun u which =>
    have hu : X.Invariant u B (X.s + X.s + 1) := which.elim (· ▸ hy.mono (by linarith only [hs])) (· ▸ hy.mul hy)
    ⟨concentrated hu, mixed u B _ hu⟩
  refine varies.not_gt ?_
  calc Var y ≤ 3 * ((2 * n + 3) * (1 / (X.N * W) ^ 2)) := tiny
    _ ≤ 3 * ((2 * X.N + X.N) * (1 / (X.N * W) ^ 2)) := by gcongr; linarith only [long]
    _ = 9 / (X.N * W) / W := by field
    _ < 1 / W := by gcongr; grw [← V_large]; norm_num

end SearchToDecision
