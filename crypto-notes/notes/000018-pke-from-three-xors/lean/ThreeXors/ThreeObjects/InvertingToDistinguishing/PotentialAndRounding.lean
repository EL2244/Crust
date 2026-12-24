import ThreeXors.Background.Probability.AveragingAndRepetition
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import ThreeXors.ThreeObjects.InvertingToDistinguishing.PredictorsAndVotes

/-! # Good pairs and rounding (Steps 2 and 3 of Lemma 15.14)

Step 1 gives a conditional mean T(b) and an average w(y, b, a) whose product has mean γ, while w² has mean at most Λγ.
Both facts are kept in one potential, the paper's φ(y, b): the mean over a of T w - w²/(2Λ).

Step 2 shows that the potential is at least T²/4, with T not too small, for many pairs of lists y and fixed hyperedges b
(`many_good_pairs`). Step 3 turns w into a sign, by comparing it with a random threshold (`rounding_keeps_correlation`)
at a scale of about Λ|T| (`exists_rounding_scale`). Values beyond that scale are clipped, and the term w²/(2Λ) of the
potential pays for the loss (`correlation_of_potential`). -/

noncomputable section
namespace Prediction
open Pke Finset Classical

variable {A : Type} (ρ : Law A) {Λ γ : ℝ}

/-! ## Step 2: good pairs -/

/-- The potential φ of a pair (y, b), in terms of T(b) and the function w(y, b, ·) of a hyperedge drawn from `ρ`. -/
def pairPotential (Λ T : ℝ) (w : A → ℝ) : ℝ := ρ.ex fun a => T * w a - 1 / (2 * Λ) * w a ^ 2

/-- A pair is good if its potential is at least T²/4, and T² is not far below its mean γ. -/
structure HasGoodPotential (Λ γ T : ℝ) (w : A → ℝ) : Prop where
  potential : T ^ 2 / 4 ≤ pairPotential ρ Λ T w
  not_small : γ / (8 * Λ) ≤ T ^ 2

/-- Completing the square: the potential is at most ΛT²/2, whatever w is. -/
theorem pairPotential_le (Λ_pos : 0 < Λ) (T : ℝ) (w : A → ℝ) : pairPotential ρ Λ T w ≤ Λ / 2 * T ^ 2 :=
  ρ.ex_le_const fun a =>
    calc T * w a - 1 / (2 * Λ) * w a ^ 2 = Λ / 2 * T ^ 2 - (w a - Λ * T) ^ 2 / (2 * Λ) := by field
      _ ≤ Λ / 2 * T ^ 2 := sub_le_self _ (by positivity)

/-- Only a good pair can have a potential above T²/4 + γ/16. -/
theorem pairPotential_le_unless_good (Λ_pos : 0 < Λ) (γ_pos : 0 < γ) (T : ℝ) (w : A → ℝ) :
    pairPotential ρ Λ T w ≤ 1 / 4 * T ^ 2 + γ / 16 + Λ / 2 * if HasGoodPotential ρ Λ γ T w then T ^ 2 else 0 := by
  have square := sq_nonneg T
  split_ifs with good
  · linarith [pairPotential_le ρ Λ_pos T w]
  obtain low | high := lt_or_ge (pairPotential ρ Λ T w) (T ^ 2 / 4)
  · linarith
  have small : T ^ 2 < γ / (8 * Λ) := not_le.1 fun not_small => good ⟨high, not_small⟩
  calc pairPotential ρ Λ T w ≤ Λ / 2 * T ^ 2 := pairPotential_le ρ Λ_pos T w
    _ ≤ Λ / 2 * (γ / (8 * Λ)) := by gcongr
    _ = γ / 16 := by field
    _ ≤ _ := by linarith

/-- **Step 2 of Lemma 15.14.** Given the moments of Step 1, with probability 1/(8Λ) over y, the pair (y, b) is good for
a fraction γ/(8Λ) of all b. -/
theorem many_good_pairs {Y B : Type} {μ : Law Y} {ν : Law B} {T : B → ℝ} {w : Y → B → A → ℝ}
    (Λ_pos : 0 < Λ) (γ_pos : 0 < γ) (T_le_one : ∀ b, T b ^ 2 ≤ 1) (T_moment : (ν.ex fun b => T b ^ 2) = γ)
    (first : (μ.ex fun y => ν.ex fun b => ρ.ex fun a => T b * w y b a) = γ)
    (second : (μ.ex fun y => ν.ex fun b => ρ.ex fun a => w y b a ^ 2) ≤ Λ * γ) :
    1 / (8 * Λ) ≤ μ.pr fun y => γ / (8 * Λ) ≤ ν.pr fun b => HasGoodPotential ρ Λ γ (T b) (w y b) := by
  -- g(y) is the part of the mean of T² that comes from good pairs.
  let g (y : Y) : ℝ := ν.ex fun b => if HasGoodPotential ρ Λ γ (T b) (w y b) then T b ^ 2 else 0
  have g_le_moment (y : Y) : g y ≤ γ :=
    (ν.ex_mono fun b => by split_ifs <;> simp [sq_nonneg]).trans_eq T_moment
  have g_le_fraction (y : Y) : g y ≤ ν.pr fun b => HasGoodPotential ρ Λ γ (T b) (w y b) :=
    ν.ex_mono fun b => by split_ifs; exacts [T_le_one b, le_rfl]
  -- The potential has mean at least γ/2, to which the other pairs contribute at most γ/4 + γ/16.
  set p := μ.pr fun y => γ / (8 * Λ) ≤ g y
  have budget : γ / 2 ≤ 3 * γ / 8 + γ / 2 * (Λ * p) :=
    calc γ / 2 = γ - 1 / (2 * Λ) * (Λ * γ) := by field
      _ ≤ μ.ex fun y => ν.ex fun b => pairPotential ρ Λ (T b) (w y b) := by
          simp only [pairPotential, Law.ex_sub, Law.ex_const_mul _ (1 / (2 * Λ)), first]
          gcongr
      _ ≤ _ := μ.ex_mono fun y => ν.ex_mono fun b => pairPotential_le_unless_good ρ Λ_pos γ_pos (T b) (w y b)
      _ = 1 / 4 * γ + γ / 16 + Λ / 2 * μ.ex g := by simp only [Law.ex_add, Law.ex_const_mul, Law.ex_const, T_moment, g]
      _ ≤ 1 / 4 * γ + γ / 16 + Λ / 2 * (γ / (8 * Λ) + γ * p) := by
          gcongr
          exact ex_le_add_mul_pr μ (by positivity) g_le_moment
      _ = 3 * γ / 8 + γ / 2 * (Λ * p) := by field
  calc 1 / (8 * Λ) ≤ p := by rw [div_le_iff₀ (by positivity)]; nlinarith
    _ ≤ _ := μ.pr_mono fun y large => large.trans (g_le_fraction y)

/-! ## Step 3: rounding -/

variable (R : ℕ) [NeZero R]

/-- Round z to a sign by comparing it with a random one of `R` evenly spaced thresholds in [-1, 1). This is the mean of
the result. -/
def meanRoundedSign (z : ℝ) : ℝ := (unif (Fin R)).ex fun t => sg (if 2 * t.1 / R - 1 < z then 0 else 1)

/-- The thresholds below z are the first ⌈R(z + 1)/2⌉, as far as there are so many. -/
theorem meanRoundedSign_eq (z : ℝ) : meanRoundedSign R z = 2 * (min (R : ℝ) ⌈R * (z + 1) / 2⌉₊ / R) - 1 := by
  have R_pos : (0 : ℝ) < R := Nat.cast_pos.2 (NeZero.pos R)
  have sign (t : ℕ) :
      sg (if 2 * t / R - 1 < z then 0 else 1) = 2 * (if t < ⌈R * (z + 1) / 2⌉₊ then 1 else 0) - 1 := by
    have below : 2 * t / R - 1 < z ↔ t < ⌈R * (z + 1) / 2⌉₊ := by
      rw [Nat.lt_ceil, sub_lt_iff_lt_add, div_lt_iff₀' R_pos, lt_div_iff₀' two_pos]
    simp only [below]
    split_ifs <;> norm_num [sg]
  simp only [meanRoundedSign, sign]
  rw [Law.ex_sub, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq, pr_unif, Fin.card_filter_val_lt]
  simp

/-- Rounding does not lower z, except by clipping it at 1. -/
theorem min_le_meanRoundedSign (z : ℝ) : min z 1 ≤ meanRoundedSign R z := by
  have R_pos : (0 : ℝ) < R := Nat.cast_pos.2 (NeZero.pos R)
  have count : R * (min z 1 + 1) / 2 ≤ min (R : ℝ) ⌈R * (z + 1) / 2⌉₊ :=
    le_min (by nlinarith [min_le_right z 1]) (by grw [min_le_left, ← Nat.le_ceil])
  calc min z 1 = 2 * (R * (min z 1 + 1) / 2 / R) - 1 := by field
    _ ≤ _ := by grw [meanRoundedSign_eq, count]

/-- Rounding raises z by at most the spacing 2/R of the thresholds, except by clipping it at -1. -/
theorem meanRoundedSign_le_max (z : ℝ) : meanRoundedSign R z ≤ max z (-1) + 2 / R := by
  have R_pos : (0 : ℝ) < R := Nat.cast_pos.2 (NeZero.pos R)
  have clipped : 0 ≤ max z (-1) + 1 := by linarith [le_max_right z (-1)]
  have count : min (R : ℝ) ⌈R * (z + 1) / 2⌉₊ ≤ R * (max z (-1) + 1) / 2 + 1 :=
    calc _ ≤ (⌈R * (max z (-1) + 1) / 2⌉₊ : ℝ) := by grw [min_le_right, ← le_max_left]
      _ ≤ _ := (Nat.ceil_lt_add_one (by positivity)).le
  calc _ ≤ 2 * ((R * (max z (-1) + 1) / 2 + 1) / R) - 1 := by grw [meanRoundedSign_eq, count]
    _ = max z (-1) + 2 / R := by field

/-- **Random rounding.** The correlation of z with any sign falls by at most z², for the clipping, plus 2/R, for the
spacing of the thresholds. -/
theorem rounding_keeps_correlation (z : ℝ) (x : F2) : z * sg x - z ^ 2 ≤ meanRoundedSign R z * sg x + 2 / R := by
  obtain sign | sign := sg_eq_one_or_neg_one x <;> rw [sign]
  · have clipping : z - z ^ 2 ≤ min z 1 := le_min (by nlinarith) (by nlinarith)
    have spacing : (0 : ℝ) ≤ 2 / R := by positivity
    linarith [min_le_meanRoundedSign R z]
  · have clipping : max z (-1) ≤ z + z ^ 2 := max_le (by nlinarith) (by nlinarith)
    linarith [meanRoundedSign_le_max R z]

/-- If β is between 2^-E and 1, then one of the `E` scales θ = 2Λ/2^η is between 2Λβ and 4Λβ. -/
theorem exists_rounding_scale (Λ_pos : 0 < Λ) {β : ℝ} {E : ℕ} [NeZero E] (le_one : β ≤ 1) (large : 1 ≤ β * 2 ^ E) :
    ∃ η : Fin E, 2 * Λ * β ≤ 2 * Λ / 2 ^ η.1 ∧ 2 * Λ / 2 ^ η.1 ≤ 4 * Λ * β := by
  -- Take the least η with β 2^(η + 1) ≥ 1.
  obtain ⟨E, rfl⟩ := Nat.exists_eq_add_one.2 (NeZero.pos E)
  obtain ⟨η, in_range, lower, upper⟩ : ∃ η < E + 1, β * 2 ^ η ≤ 1 ∧ 1 ≤ β * 2 ^ (η + 1) := by
    induction E with
    | zero => exact ⟨0, one_pos, by simpa using le_one, large⟩
    | succ E ih =>
      obtain least | earlier := le_total (β * 2 ^ (E + 1)) 1
      · exact ⟨E + 1, by omega, least, large⟩
      · exact (ih earlier).imp fun η h => ⟨by omega, h.2⟩
  refine ⟨⟨η, in_range⟩, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linear_combination 2 * Λ * lower
  · rw [div_le_iff₀ (by positivity)]
    linear_combination 2 * Λ * upper

/-- **The estimate in Step 3 of Lemma 15.14.** Let `v` be a real prediction of the bits `l` whose potential, with β for
T, is at least β²/4. If θ is between 2Λβ and 4Λβ, then v/θ has correlation at least 1/(32Λ) with `l` after rounding. -/
theorem correlation_of_potential (v : A → ℝ) (l : A → F2) {β θ : ℝ} (Λ_pos : 0 < Λ) (β_pos : 0 < β) (fine : 64 * Λ ≤ R)
    (θ_lower : 2 * Λ * β ≤ θ) (θ_upper : θ ≤ 4 * Λ * β)
    (potential : β ^ 2 / 4 ≤ pairPotential ρ Λ β fun a => v a * sg (l a)) :
    1 / (32 * Λ) ≤ ρ.ex fun a => meanRoundedSign R (v a / θ) * sg (l a) := by
  have θ_pos : 0 < θ := lt_of_lt_of_le (by positivity) θ_lower
  -- As θ is not too small, the quadratic term of the potential pays for the clipping.
  have pays : β / θ ≤ 1 / (2 * Λ) := by rw [div_le_div_iff₀ θ_pos (by positivity)]; linarith
  have pointwise (a : A) : β * (v a * sg (l a)) - 1 / (2 * Λ) * (v a * sg (l a)) ^ 2 ≤
      β * θ * (meanRoundedSign R (v a / θ) * sg (l a) + 2 / R) :=
    calc _ = β * (v a * sg (l a)) - 1 / (2 * Λ) * v a ^ 2 := by rw [mul_pow, sq (sg _), sg_mul_self, mul_one]
      _ ≤ β * (v a * sg (l a)) - β / θ * v a ^ 2 := by grw [pays]
      _ = β * θ * (v a / θ * sg (l a) - (v a / θ) ^ 2) := by field
      _ ≤ _ := by grw [rounding_keeps_correlation R]
  have mean := potential.trans (ρ.ex_mono pointwise)
  rw [Law.ex_const_mul, Law.ex_add, Law.ex_const, ← div_le_iff₀' (by positivity)] at mean
  -- As θ is not too large, enough correlation is left.
  calc 1 / (32 * Λ) = β ^ 2 / 4 / (β * (4 * Λ * β)) - 2 / (64 * Λ) := by field
    _ ≤ β ^ 2 / 4 / (β * θ) - 2 / R := by gcongr
    _ ≤ _ := sub_le_iff_le_add.2 mean

end Prediction
