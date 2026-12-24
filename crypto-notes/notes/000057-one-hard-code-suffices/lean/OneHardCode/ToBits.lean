import OneHardCode.ToBits.ManySamples
import OneHardCode.Blocks.Reductions
import OneHardCode.Rules.Circuits
import Shared.Cryptography.Noise.LPN
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Numerical

/-!
# Step 4: from block decoding to LPN

Three instances of block decoding give samples whose errors come in long blocks (`low_rate_code`, `long_values`). Their noise
rate is almost the inverse of the ratio between the dimension and the block length. Each use of the product lemma multiplies the
dimension of LPN by that ratio and its noise by that rate (`lpn_at_powers`), so many uses make the first block length irrelevant.

These are the five stages of the paper's Proposition 18.3. All sizes are powers of `t = 2 ^ s`, and this file chooses the exponents.
-/

namespace OneHardCode
open Complexity Cryptography Fintype Filter

/-- The conclusion of Step 3, with a larger unit `t`: there are `t²` times as many blocks as block rows, and `t²` are active. -/
theorem blockDecoding_tight (h : ∀ μ > 1, BlocksAreHard μ) (a : ℕ) : BlockDecoding a (a + 2) 2 := by
  obtain ⟨c, h⟩ := h (1 + 1 / (a + 1)) (lt_add_of_pos_right _ (by positivity))
  obtain ⟨a₀, h⟩ := eventually_atTop.1 h
  obtain ⟨T, hT⟩ : ∃ T, T = a₀ + c + 1 := ⟨_, rfl⟩
  obtain ⟨n, few, h⟩ := h (T * a + a₀) (by omega)
  have fewer : n < T * (a + 2) := (Nat.cast_lt (α := ℝ)).1 <| few.trans_lt <|
    (mul_lt_mul_of_pos_left (Nat.cast_lt.2 (by omega : T * a + a₀ < T * a + T)) (by positivity)).trans_eq
      (by push_cast; field_simp; ring)
  obtain ⟨l₀, h⟩ := eventually_atTop.1 h
  have pos : 0 < T := by omega
  refine (eventually_ge_atTop l₀).mono fun l hl => ((h (T * l) (hl.trans (Nat.le_mul_of_pos_left l pos))).comp (· / T + 1) T
    (.of_forall fun s => (Nat.lt_mul_div_succ s pos).le)).mp ((eventually_ge_atTop ((n + T * l + c) * T)).mono fun s hs ε h => ?_)
  have large := (Nat.le_div_iff_mul_le pos).2 hs
  have down {x y : ℕ} (le : T * x ≤ y) : (2 ^ s) ^ x ≤ (2 ^ (s / T + 1)) ^ y := by
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by
      linarith [Nat.mul_le_mul_right x (Nat.lt_mul_div_succ s pos).le, Nat.mul_le_mul_left (s / T + 1) le])
  have up {x y : ℕ} (lt : y + 1 ≤ T * x) (le : y ≤ s / T) : (2 ^ (s / T + 1)) ^ y ≤ (2 ^ s) ^ x := by
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by linarith [Nat.mul_le_mul_right x (Nat.mul_div_le s T), Nat.mul_le_mul_left (s / T) lt])
  refine HardErrors.mono h ?_ ?_ ?_ ?_ (up (by omega) (by omega)) le_rfl <;> simp only [card_fin]
  exacts [down (by rw [mul_add]; omega), up fewer (by omega), up (by rw [mul_add]; omega) (by omega), down le_rfl]

theorem one_div_power_le_one (s x : ℕ) : (1 / ((2 ^ s) ^ x : ℕ) : ℝ) ≤ 1 :=
  div_le_one_of_le₀ (Nat.one_le_cast.2 (Nat.pow_pos s.two_pow_pos)) (by positivity)

/-- Two random tables on `f s` segments of `f + 1` bits have an overlap of at most `t²` on average. -/
theorem mean_overlap_le (f s : ℕ) : (1 + 1 / (card (Fin f) + 1) : ℝ) ^ (f * s) ≤ ((2 ^ s) ^ 2 : ℕ) := by
  have base : (1 + 1 / (f + 1) : ℝ) ^ f ≤ 2 ^ 2 := calc
    _ ≤ (1 + 1 / (f + 1) : ℝ) ^ (f + 1) := pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) f.le_succ
    _ ≤ Real.exp 1 := by simpa using Real.one_add_inv_pow_le_exp (n := f + 1)
    _ ≤ _ := by linarith [Real.exp_one_lt_three]
  rw [card_fin, pow_mul, Nat.pow_right_comm]
  exact (pow_le_pow_left₀ (by positivity) base s).trans_eq (by norm_num)

/-- **Stages 1 to 3.** Equations in `t ^ (k + 40)` sets of `t ^ (l + 2)` rows look uniform, although they outnumber the unknowns and
only a fraction `t ^ (-k - 2)` of the sets is noisy. -/
theorem low_rate_code (hard : ∀ a, BlockDecoding a (a + 2) 2) (k : ℕ) : ∀ᶠ l in atTop, Negligibly fun s ε =>
    ∃ (J N : Type) (_ : Fintype J) (_ : Fintype N), card J = (2 ^ s) ^ (k + 40) ∧ card N ≤ (2 ^ s) ^ (l + k + 37) ∧
      IndependentNoise J (Fin ((2 ^ s) ^ (l + 2))) N (1 / ((2 ^ s) ^ (k + 2) : ℕ)) ε := by
  -- A table has `t ^ f` rows and `t ^ (f²)` columns.
  obtain ⟨f, hf⟩ : ∃ f, f = k + 25 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, f * f = a + 2 := ⟨f * f - 2, by have := Nat.le_mul_self f; omega⟩
  obtain ⟨l₀, hard⟩ := eventually_atTop.1 (Eventually.and (hard a) (hard (a + 2 * f + 7)))
  refine (eventually_ge_atTop (l₀ + a + f)).mono fun l hl => ?_
  obtain ⟨b, hb⟩ : ∃ b, a + (b + 2 + f) = l + 3 := ⟨l + 1 - a - f, by omega⟩
  refine (hard (b + 2 + f) (by omega)).1.reduce₂ (hard b (by omega)).2 (a + 2 * f + 15)
    (fun N ε => 2 * (N + 1) * √((N + 1) * (2 * (N * (N * ε)) + 3 * ε)) + (2 * (N * (N * ε)) + 3 * ε))
    (fun _ _ _ _ => by negligible) (.of_forall fun s ε scale ε₁ le₁ first ε₂ le₂ second => ?_)
  have hε := scale.nonneg
  obtain ⟨D⟩ := exists_design (Fin f) (f * s) ((2 ^ s) ^ 15) (mean_overlap_le f s)
  have rows : card (Fin (f * s) → F2) = (2 ^ s) ^ f := by simp [← pow_mul, mul_comm]
  have columns : card (Fin (f * s) → Fin f → F2) = (2 ^ s) ^ (a + 2) := by simp [← pow_mul, ← ha, mul_comm, mul_left_comm]
  have entries := (card_congr (D.table ⟨0, by positivity⟩)).symm.trans ((card_prod _ _).trans (congrArg₂ _ rows columns))
  have sets : card (Fin ((2 ^ s) ^ 15) × (Fin (f * s) → F2)) = (2 ^ s) ^ 38 * (2 ^ s) ^ (k + 2) := by
    rw [card_prod, card_fin, rows, ← pow_add, ← pow_add]; congr 1; omega
  have : Nonempty (Fin ((2 ^ s) ^ b)) := ⟨⟨0, by positivity⟩⟩
  have few := D.fewNoisySets (C := Fin ((2 ^ s) ^ (b + 2))) (g := 2 ^ s)
    (HardErrors.mono first le_rfl (by rw [columns, card_fin]) le_rfl (by rw [card_prod, rows]; powers scale) le_rfl le₁)
    (HardErrors.weaken second le₂) (by rw [card_prod, entries]; powers scale) scale.lower
  refine ⟨_, _, inferInstance, inferInstance, sets.trans (by ring), ?unknowns,
    Near.mono (few.independent (g := 2 ^ s) (by powers scale) (by positivity) (one_div_power_le_one s _) ?mean
      (scale.lower.trans (le_add_of_nonneg_of_le (by positivity) (by linarith)))) ?advantage⟩
  case unknowns => powers scale
  case mean =>
    rw [sets, Nat.cast_mul (_ ^ 38), mul_one_div, mul_div_cancel_right₀ _ (by positivity), Nat.cast_le]
    powers scale
  case advantage =>
    rw [sets]
    gcongr 2 * (((?_ : ℕ) : ℝ) + 1) * √((((?_ : ℕ) : ℝ) + 1) * (2 * (((?_ : ℕ) : ℝ) * (((?_ : ℕ) : ℝ) * ε)) + 3 * ε)) +
      (2 * (((?_ : ℕ) : ℝ) * (((?_ : ℕ) : ℝ) * ε)) + 3 * ε) <;> powers scale

/-- **Stage 4.** Samples with `t ^ l` bits of value and the noise rate `t ^ (-k)` are hard in dimension `t ^ (l + k + 42)`. -/
theorem long_values (hard : ∀ a, BlockDecoding a (a + 2) 2) (k : ℕ) : ∀ᶠ l in atTop, ∀ C, Negligibly fun s ε =>
    ∃ (K : Type) (_ : Fintype K), card K ≤ (2 ^ s) ^ (l + k + 42) ∧
      NoisySamples (Fin ((2 ^ s) ^ C)) K (Fin ((2 ^ s) ^ l) → F2) (1 / ((2 ^ s) ^ k : ℕ)) ε := by
  filter_upwards [low_rate_code hard k, hard (k + 38)] with l code blocks C
  refine code.reduce₂ blocks (C + 2) (fun N ε => 2 * (N * ε) + 3 * (2 * (N + 1) * √ε + ε)) (fun _ _ _ _ => by negligible)
    (.of_forall fun s ε scale ε₁ le₁ ⟨J, N, _, _, sets, _, code⟩ ε₂ le₂ blocks => ?_)
  have hε := scale.nonneg
  refine ⟨J × Fin ((2 ^ s) ^ (l + 2)), inferInstance, by rw [card_prod, sets]; powers scale,
    (IndependentNoise.samples (g := 2 ^ s) (Near.mono code le₁)
      (HardErrors.mono blocks le_rfl (by rw [sets]; powers scale) le_rfl le_rfl le_rfl le₂) (by positivity)
      (one_div_power_le_one s _) (le_of_eq (by push_cast; field_simp; ring)) (one_div_power_le_one s _) (by powers scale)
      scale.lower).mono ?_⟩
  gcongr 2 * (((?_ : ℕ) : ℝ) * ε) + 3 * (2 * (((?_ : ℕ) : ℝ) + 1) * √ε + ε) <;> powers scale

/-- Single bits with the noise rate `t ^ (-r)` are hard in some dimension up to `t ^ d`. -/
def LPNAtPowers (d r : ℕ) : Prop := ∀ C, Negligibly fun s ε =>
  ∃ (W : Type) (_ : Fintype W), card W ≤ (2 ^ s) ^ d ∧ NoisySamples (Fin ((2 ^ s) ^ C)) W F2 (1 / ((2 ^ s) ^ r : ℕ)) ε

/-- **Stage 5.** Each use of the product lemma adds `k + 45` to the exponent of the dimension, and `k` to that of the noise. -/
theorem lpn_at_powers (hard : ∀ a, BlockDecoding a (a + 2) 2) (k : ℕ) : ∃ d₀, ∀ i, LPNAtPowers (d₀ + i * (k + 45)) (i * k + 1) := by
  obtain ⟨l₀, long⟩ := eventually_atTop.1 ((long_values hard 1).and (long_values hard (k + 1)))
  refine ⟨l₀ + 1 + 42, fun i C => ?_⟩
  induction i with
  | zero =>
    simp only [zero_mul, add_zero, zero_add]
    exact ((long l₀ le_rfl).1 C).mp (.of_forall fun s ε ⟨K, _, le, h⟩ =>
      ⟨K, _, le, h.shorter (by simpa using Nat.one_le_iff_ne_zero.2 (by positivity))⟩)
  | succ i ih =>
    refine ih.reduce₂ ((long (l₀ + 1 + 42 + i * (k + 45) + 1) (by omega)).2 C) 0 (fun _ ε => ε + ε + ε) (fun _ _ _ _ => by negligible)
      (.of_forall fun s ε scale ε₁ le₁ ⟨W, _, _, bits⟩ ε₂ le₂ ⟨K, _, _, long⟩ => ?_)
    rw [Nat.succ_mul, Nat.succ_mul]
    have inverse {x y : ℕ} (pos : 0 < x) (le : x ≤ y) : (1 / y : ℝ) ≤ 1 / x := one_div_natCast_le pos le
    have P1 := one_div_power_le_one s k
    refine ⟨K ⊕ W, inferInstance, by powers scale, ?_⟩
    replace long := (long.mono le₂).shorter (V' := (W → F2) × F2) (by simp only [dim_prod, dim_fun, dim_F2, mul_one]; powers scale)
    convert (long.more_noise (by positivity)
      ((inverse (x := (2 ^ s) ^ k * 2) (by positivity) (by powers scale)).trans_eq (by push_cast; rw [div_div]))
      (by linarith : (1 / ((2 ^ s) ^ k : ℕ) : ℝ) / 2 ≤ 1)).product (bits.mono le₁) (by positivity) P1 (by positivity)
      ((inverse two_pos (by powers scale)).trans_eq (by simp)) using 1
    push_cast
    field_simp
    ring

/-- Noisy samples with one bit of value are LPN, as the shared library defines it. -/
theorem NoisySamples.decisionHard {M W : Type} [Fintype M] [Fintype W] {η ε : ℝ} (h : NoisySamples M W F2 η ε)
    (η0 : 0 ≤ η) (η1 : η ≤ 1) (S : ℕ) : (iidEquations M W (bernoulliBit (η / 2))).DecisionHard S ((S + 1) * ε) := by
  have sample (s : W → F2) : noisy η (law fun v => (v, codeword s v)) =
      ((unif (W → F2)).prod (bernoulliBit (η / 2))).map fun x => (x.1, codeword s x.1 + x.2) := Law.ext' fun φ => by
    rw [ex_noisy η0 η1, ex_unif_pair, ex_law, ← Law.ex_const_mul, ← Law.ex_const_mul, ← Law.ex_add, Law.ex_map, Law.ex_prod]
    refine Law.ex_congr _ fun v => ?_
    rw [← ex_unif_comp (law_add_left (codeword s v)), ex_unif_F2, ex_bernoulliBit (by linarith) (by linarith), add_zero]
    ring
  refine ((Near.image h (fun x => (Matrix.of fun m => (x m).1, fun m => (x m).2)) fun y => ⟨fun m => (y.1 m, y.2 m), rfl⟩).congr ?_
    unif_prod_unif.symm).indist S
  simp only [sample, Law.iid, Law.pi_map, Law.pi_prod, ← unif_pi, NoisyEquations.sample_eq, iidEquations]
  rw [← law_bijective (Matrix.of (m := M) (n := W) (α := F2)).bijective]
  reorder

/-- From powers of two to every dimension `n`: choose `t` with `t ^ (d + 1) ≤ n ≤ t ^ (d + 2)`, and add unknowns and noise. -/
theorem LPNAtPowers.decisionLPN {d r : ℕ} {φ : ℝ} (h : LPNAtPowers d r) (pos : 0 < φ) (rate : φ * (d + 2) ≤ r) :
    DecisionLPN Polynomially fun n => (n : ℝ) ^ (-φ) := fun c => by
  have top : Tendsto (fun n => Nat.log 2 n / (d + 1)) atTop atTop := tendsto_atTop.2 fun b =>
    (eventually_ge_atTop (2 ^ (b * (d + 1)))).mono fun n hn =>
      (Nat.le_div_iff_mul_le d.succ_pos).2 (Nat.le_log_of_pow_le one_lt_two hn)
  obtain ⟨N, hN⟩ : ∃ N, N = (d + 2) * c + (d + 2) + 1 := ⟨_, rfl⟩
  have half : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-φ) ≤ 1 / 2 := by growth
  filter_upwards [top.eventually (((h ((d + 2) * c)).eventually (2 * N + 1)).and (eventually_ge_atTop (d + 4))), half,
    eventually_gt_atTop 0] with n ⟨⟨ε, small, W, _, few, hard⟩, large⟩ half hn m samples
  have lower := (Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self _ (d + 1))).trans (Nat.pow_log_le_self 2 hn.ne')
  have upper := (Nat.lt_pow_succ_log_self one_lt_two n).le.trans
    (Nat.pow_le_pow_right (j := Nat.log 2 n / (d + 1) * (d + 2)) two_pos (by
      have := Nat.lt_mul_div_succ (Nat.log 2 n) (Nat.add_one_pos d); rw [Nat.succ_eq_add_one]; linarith))
  rw [pow_mul] at lower upper
  generalize Nat.log 2 n / (d + 1) = s at *
  have big : 16 ≤ 2 ^ s := Nat.pow_le_pow_right (i := 4) two_pos (by omega)
  have scale := Scale.of_large big
  have power (k) : n ^ k ≤ (2 ^ s) ^ ((d + 2) * k) := (Nat.pow_le_pow_left upper k).trans (pow_mul _ _ _).ge
  have := power c
  replace samples := samples.trans (power c)
  have := hard.nonneg
  have wide := (hard.decisionHard (by positivity) (one_div_power_le_one s r) ((2 ^ s) ^ (N + 1))).wider
    (κ' := Fin n) (S := (2 ^ s) ^ N) ringCirc_F2 (few.trans (scale.le.trans (lower.trans (card_fin n).ge))) (by powers scale)
  refine Indist.mono (lpn_decision_mono (S := n ^ c) wide le_rfl samples ?_ half (by powers scale)) le_rfl ?_
  · refine (half_le_self (by positivity)).trans ?_
    rw [Real.rpow_neg n.cast_nonneg, one_div]
    refine inv_anti₀ (by positivity) ((Real.rpow_le_rpow n.cast_nonneg (Nat.cast_le.2 upper) pos.le).trans ?_)
    rw [Nat.cast_pow (2 ^ s), Nat.cast_pow (2 ^ s), ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 scale.pos) (by push_cast; linarith)
  · refine (mul_le_mul_of_nonneg_left small (by positivity)).trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_mul']
    exact_mod_cast (by powers scale : ((2 ^ s) ^ (N + 1) + 1) * n ^ c ≤ (2 ^ s) ^ (2 * N + 1))

/-- **Step 4** (Proposition 18.3). Block decoding with hardly more blocks than block rows gives LPN at every rate `n ^ (-φ)`. -/
theorem lpn_of_blocks (h : ∀ μ > 1, BlocksAreHard μ) {φ : ℝ} (pos : 0 < φ) (less : φ < 1) :
    DecisionLPN Polynomially fun n => (n : ℝ) ^ (-φ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (46 / (1 - φ))
  obtain ⟨d₀, hard⟩ := lpn_at_powers (blockDecoding_tight h) k
  refine (hard (d₀ + 2)).decisionLPN pos ?_
  rw [div_lt_iff₀ (by linarith)] at hk
  have step : φ * (k + 46) ≤ k := by linarith
  push_cast
  linarith [mul_le_mul_of_nonneg_left step (by positivity : (0 : ℝ) ≤ d₀ + 2)]

end OneHardCode
