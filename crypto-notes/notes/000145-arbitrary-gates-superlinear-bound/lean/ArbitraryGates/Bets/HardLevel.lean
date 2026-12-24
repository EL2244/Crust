import ArbitraryGates.Bets.Unpredictable
import ArbitraryGates.Bets.WideGates
import ArbitraryGates.Bets.CommonBits
import ArbitraryGates.Bets.CNFs
import Shared.LinearAlgebra.GrowthTactic

/-! # An unpredictable level is hard in all three models (Sections 7.1 to 7.3)

Let `A` be large. With about `A` wires for each bit, or `A` probes, or clauses of width `k` where `k ^ k ≤ A`, each of
the three bets gives a predictor with fewer than `A ^ 9` gates for each bit. Its advantage does not depend on `A`. So
none of this is possible at a level where `A ^ 9` gates for each bit do not predict.

The second half of the file takes `A` to be (log n)ᶜ, for a level with more than n/6 bits of words. -/

noncomputable section
namespace ArbitraryGates
open Complexity Filter Real Superlinear
variable {L : ℕ} {c : ℝ}

/-! ## The three bets -/

/-- Call a gate wide if it has more than `6 * A * L ^ 15` inputs. There is at most one such gate for every `L ^ 15`
bits. -/
theorem eventually_not_hasWires (base : 2 ≤ L) : ∀ᶠ A : ℕ in atTop, ∀ j T, Unpredictable L j (A ^ 9) →
    0 < len (Words L j T) → ¬HasWires (sortBlocks L j T) (6 * A * len (Words L j T)) := by
  have cheap : ∀ᶠ A : ℕ in atTop, 6 * A * lookupGates (6 * A * L ^ 15) + 2 ≤ A ^ 9 := by unfold lookupGates; growth
  filter_upwards [cheap] with A cheap j T hard pos wires
  obtain ⟨E, length⟩ : ∃ E, len (Words L j T) = L ^ 15 * E :=
    ⟨T * blockLength L j * (128 * L * L ^ j), by lengths; rw [wordLength, addressLength]; ring⟩
  rw [length, ← mul_assoc] at wires
  refine hard.not_lucky base pos ?_ ?_ wires.lucky <;> rw [length]
  · exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _ cheap)
  · exact le_of_eq (by ring)

/-- With `4 ^ A` copies, the bet on how many of them reach each node takes few bits for each copy. -/
theorem eventually_not_hasProbes (base : 2 ≤ L) : ∀ᶠ A : ℕ in atTop, ∀ j T r, Unpredictable L j (A ^ 9) →
    2 * L ^ 15 * r < len (Words L j T) → ¬HasProbes (sortBlocks L j T) r A := by
  have cheap : ∀ᶠ A : ℕ in atTop, 5 * (A + 1) * lookupGates (A + A) + 2 ≤ A ^ 9 := by unfold lookupGates; growth
  have short : ∀ᶠ A : ℕ in atTop, 2 * L ^ 15 * (A * (A + A + 1)) ≤ 2 ^ A := by growth
  filter_upwards [cheap, short] with A cheap short j T r hard few probes
  have keys := keys_le_words base j T
  refine hard.not_lucky base (by omega) ?_ ?_ (probes.lucky (q := A + A) (by rw [len_prod]; omega) (by omega))
  · rw [len_prod]
    generalize len (Words L j T) = ν at keys ⊢
    calc _ ≤ (A + 1) * ((3 * ν + (ν + ν)) * (2 ^ (A + A) * lookupGates (A + A))) + 2 * (2 ^ (A + A) * ν) := by gcongr
      _ ≤ _ := le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _ cheap)
  · rw [pow_add]
    linarith [Nat.mul_le_mul_left (2 ^ A * 2 ^ A) few.le, Nat.mul_le_mul_left (2 ^ A * len (Words L j T)) short]

/-- Sparsification is given half of the exponent, and the weight of the CNFs must make up the other half. -/
theorem eventually_heavy_threshold (base : 2 ≤ L) : ∀ᶠ A : ℕ in atTop, ∀ j T k m, Unpredictable L j (A ^ 9) →
    0 < len (Words L j T) → k ^ k ≤ A → IsThresholdOfCNFs (sortingForm L j T) k m →
    (2 : ℝ) ^ (len (Words L j T) / (2 * L ^ 15) : ℝ) ≤ 4 * m + 1 := by
  obtain ⟨C, one, bet⟩ := bet_on_cnf
  have unit : (1 : ℝ) ≤ L ^ 15 := one_le_pow₀ (mod_cast (by omega : 1 ≤ L))
  obtain ⟨k₀, wide⟩ := exists_nat_ge (C * (6 * L ^ 15))
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop ((k₀ + 2) ^ (k₀ + 2))] with A three large
  intro j T k m hard pos narrow threshold
  -- We may assume that the width is at least a large constant.
  obtain ⟨k, above, narrow, threshold⟩ : ∃ k ≥ k₀ + 2, k ^ k ≤ A ∧ IsThresholdOfCNFs (sortingForm L j T) k m :=
    (le_total (k₀ + 2) k).elim (⟨k, ·, narrow, threshold⟩) fun le => ⟨_, le_rfl, large, threshold.mono le⟩
  obtain ⟨guess, s, circuit, size, advantage⟩ := bet (η := (6 * L ^ 15)⁻¹) (by omega) (by positivity)
    (inv_lt_one_of_one_lt₀ (by linarith)) threshold
  have input : (len (Keys L j T × Words L j T × Words L j T) : ℝ) ≤ 3 * len (Words L j T) :=
    mod_cast by rw [len_prod, len_prod]; have := keys_le_words base j T; omega
  have weak := hard T pos guess
  generalize len (Words L j T) = ν at input weak ⊢
  have small : (s : ℝ) ≤ A ^ 9 * ν :=
    calc (s : ℝ) ≤ (k * k) ^ (4 * k) * (3 * ν) := by
          rw [div_inv_eq_mul, mul_right_comm C] at size
          exact size.trans (by gcongr (?_ * _) ^ _ * ?_; exact wide.trans (mod_cast by omega))
      _ = (k ^ k) ^ 8 * 3 * ν := by ring
      _ ≤ A ^ 8 * A * ν := by gcongr <;> assumption_mod_cast
  refine (one_le_div (by positivity)).1 (advantage.trans ?_)
  calc _ ≤ (4 * m + 1) * (2 : ℝ) ^ ((6 * L ^ 15 : ℝ)⁻¹ * (3 * ν)) * (2 : ℝ) ^ (-(ν / L ^ 15 : ℝ)) := by
        gcongr
        exacts [abs_nonneg _, one_le_two, (weak (circuit.mono (mod_cast small))).le]
    _ = _ := by
        rw [mul_assoc, ← rpow_add two_pos, div_eq_mul_inv (4 * _ + 1), ← rpow_neg two_pos.le]
        congr 2
        field_simp
        ring

/-! ## In terms of the length of the input -/

theorem tendsto_ceil_log_rpow (pos : 0 < c) : Tendsto (fun n : ℕ => ⌈logb 2 n ^ c⌉₊) atTop atTop := by growth

/-- **Section 7.1.** -/
theorem eventually_manyWires (base : 2 ≤ L) (pos : 0 < c) : ∀ᶠ n : ℕ in atTop, ∀ j T,
    Unpredictable L j (⌈logb 2 n ^ c⌉₊ ^ 9) → n < 6 * len (Words L j T) → NeedsManyWires (sortBlocks L j T) n c := by
  filter_upwards [(tendsto_ceil_log_rpow pos).eventually (eventually_not_hasWires base)] with n none
  intro j T hard long s wires
  have many := le_of_not_ge fun le => none j T hard (by omega) (wires.mono le)
  calc n * logb 2 n ^ c ≤ n * ⌈logb 2 n ^ c⌉₊ := by gcongr; exact Nat.le_ceil _
    _ ≤ s := mod_cast by linarith [Nat.mul_le_mul_right ⌈logb 2 n ^ c⌉₊ long.le]

/-- **Section 7.2,** with the paper's ε. -/
theorem eventually_manyProbes (base : 2 ≤ L) (pos : 0 < c) : ∀ᶠ n : ℕ in atTop, ∀ j T,
    Unpredictable L j (⌈logb 2 n ^ c⌉₊ ^ 9) → n < 6 * len (Words L j T) →
    NeedsManyProbes (sortBlocks L j T) n (1 / (13 * L ^ 15)) c := by
  filter_upwards [(tendsto_ceil_log_rpow pos).eventually (eventually_not_hasProbes base)] with n none
  intro j T hard long d probes
  have few : 13 * L ^ 15 * ⌊1 / (13 * L ^ 15) * (n : ℝ)⌋₊ ≤ (n : ℝ) := by
    rw [← le_div_iff₀' (by positivity), one_div_mul_eq_div]
    exact Nat.floor_le (by positivity)
  generalize ⌊1 / (13 * L ^ 15) * (n : ℝ)⌋₊ = r at few probes
  replace few : 13 * L ^ 15 * r ≤ n := mod_cast few
  exact Nat.ceil_le.1 (le_of_not_ge fun le => none j T r hard (by linarith [Nat.zero_le (L ^ 15 * r)]) (probes.mono le))

/-- This is where the bound on the width in Theorem 5.2 comes from. -/
theorem eventually_pow_self_le (c : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    k ≤ c * logb 2 (logb 2 n) / logb 2 (logb 2 (logb 2 n)) → (k : ℝ) ^ k ≤ logb 2 n ^ c := by
  have log := tendsto_logb_atTop one_lt_two
  have once := log.comp tendsto_natCast_atTop_atTop
  filter_upwards [once.eventually_gt_atTop 0, (log.comp once).eventually_gt_atTop 0,
    (log.comp (log.comp once)).eventually_gt_atTop (max c 0)] with n first second third k narrow
  simp only [Function.comp_apply, max_lt_iff] at first second third
  generalize logb 2 n = x at *
  calc (k : ℝ) ^ k ≤ logb 2 x ^ k := by
        gcongr
        exact narrow.trans ((div_le_iff₀' third.2).2 (mul_le_mul_of_nonneg_right third.1.le second.le))
    _ = 2 ^ (k * logb 2 (logb 2 x)) := by rw [two_rpow_mul_logb second, rpow_natCast]
    _ ≤ 2 ^ (c * logb 2 x) := rpow_le_rpow_of_exponent_le one_le_two ((le_div_iff₀ third.2).1 narrow)
    _ = x ^ c := two_rpow_mul_logb first c

/-- This bound outgrows every constant. -/
theorem eventually_width_allowed (pos : 0 < c) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, k ≤ c * logb 2 (logb 2 n) / logb 2 (logb 2 (logb 2 n)) := by
  have log := tendsto_logb_atTop one_lt_two
  refine (log.comp (log.comp tendsto_natCast_atTop_atTop)).eventually (p := fun x => k ≤ c * x / logb 2 x) ?_
  filter_upwards [((isLittleO_logb_id_atTop (b := 2)).const_mul_left (k : ℝ)).bound pos, eventually_gt_atTop 1]
    with x le large
  rw [le_div_iff₀ (logb_pos one_lt_two large)]
  exact (le_abs_self _).trans (le.trans_eq (congrArg _ (abs_of_pos (one_pos.trans large))))

/-- **Section 7.3,** with the paper's ε. -/
theorem eventually_manyCNFs (base : 2 ≤ L) (pos : 0 < c) : ∀ᶠ n : ℕ in atTop, ∀ j T,
    Unpredictable L j (⌈logb 2 n ^ c⌉₊ ^ 9) → n < 6 * len (Words L j T) →
    NeedsManyCNFs (sortingForm L j T) n (1 / (13 * L ^ 15)) c := by
  have gap {ε : ℝ} (pos : 0 < ε) : ∀ᶠ n : ℕ in atTop, 4 * (2 : ℝ) ^ (ε * n) + 1 < 2 ^ (13 / 12 * ε * n) := by growth
  filter_upwards [(tendsto_ceil_log_rpow pos).eventually (eventually_heavy_threshold base), eventually_pow_self_le c,
    gap (ε := 1 / (13 * L ^ 15)) (by positivity)] with n heavy width gap
  refine fun j T hard long => .of_threshold fun k m narrow light threshold => gap.not_ge ?_
  calc (2 : ℝ) ^ (13 / 12 * (1 / (13 * L ^ 15)) * n : ℝ)
      ≤ 2 ^ (13 / 12 * (1 / (13 * L ^ 15)) * (6 * len (Words L j T)) : ℝ) :=
        rpow_le_rpow_of_exponent_le one_le_two (by gcongr; exact_mod_cast long.le)
    _ = 2 ^ (len (Words L j T) / (2 * L ^ 15) : ℝ) := by congr 1; field_simp; ring
    _ ≤ 4 * m + 1 := heavy j T k m hard (by omega) (mod_cast (width k narrow).trans (Nat.le_ceil _)) threshold
    _ ≤ _ := by gcongr

end ArbitraryGates
