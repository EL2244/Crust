import FeistelBeyondBirthday.Statements
import FeistelBeyondBirthday.Contracting.Explicit
import Shared.LinearAlgebra.Sums
import Shared.LinearAlgebra.GrowthTactic

/-! # Contracting networks (Theorem 7.2)

The numbers `p` of windows and `m` of subnetworks are chosen so that both rates in the explicit bound are `O(q ^ (-c))`. -/

noncomputable section
namespace FeistelBeyondBirthday
open Filter Finset Real

namespace Contracting

theorem series_le {first : ℕ} {rate slope D a : ℝ} (h0 : 0 ≤ rate) (ha : rate ≤ a) (half : a ≤ 1 / 2) (hs : 0 ≤ slope) (hD : 0 < D) :
    series first rate slope D ≤ 2 * a ^ first := by
  refine le_trans (sum_le_sum fun t ht => ?_) (sum_pow_le_two_mul_pow (h0.trans ha) half fun t ht => (mem_Icc.1 ht).1)
  have : t / D ≤ 1 := (div_le_one hD).2 ((Nat.le_floor_iff hD.le).1 (mem_Icc.1 ht).2)
  gcongr
  exact (mul_le_of_le_one_right h0 (rpow_le_one (by positivity) this hs)).trans ha

theorem bounds_small {n p m : ℕ} {g c : ℝ} (hn : 0 < n) (hg : 2 < g) (hc : 0 < c) (hp : 4 + c ≤ (p - 2) * (g - 2))
    (hm : n + 2 + g + c ≤ share n g * m * g) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ q : ℕ in atTop,
      Admissible q n g p ∧ m * failureBound q n g p ≤ C * q ^ (-c) ∧ biasBound q n g p m ≤ (C * q ^ (-c)) ^ 2 := by
  have p2 : (0 : ℝ) ≤ p - 2 := by nlinarith
  have m1 : 0 ≤ share n g * m - 1 := by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  obtain ⟨A, hA, rates⟩ : ∃ A : ℝ, 0 < A ∧ ∀ q : ℝ, 1 ≤ q → failureRate q n g p ≤ A * q ^ (-c) ∧ biasRate q n g p m ≤ A * q ^ (-c) := by
    refine ⟨max (failureRate 1 n g p) (biasRate 1 n g p m), lt_max_of_lt_left (by unfold failureRate; positivity), fun q hq => ?_⟩
    simp only [failureRate, biasRate, one_rpow, mul_one]
    exact ⟨mul_le_mul (le_max_left ..) (rpow_le_rpow_of_exponent_le hq (by linarith)) (by positivity) (by positivity),
      mul_le_mul (le_max_right ..) (rpow_le_rpow_of_exponent_le hq (by linarith)) (by positivity) (by positivity)⟩
  refine ⟨4 * m * p * A + 2 * 2 ^ m * A, by positivity, ?_⟩
  have g0 : 0 < g := by linarith
  have tiny (K : ℝ) : ∀ᶠ q : ℕ in atTop, K * (q : ℝ) ^ (-c) ≤ 1 / 2 := by growth
  have huge (K : ℝ) : ∀ᶠ q : ℕ in atTop, K ≤ (q : ℝ) ^ g := by growth
  filter_upwards [eventually_gt_atTop 0, tiny A, tiny (4 * p * A), huge (subnetworkRounds n p)] with q pos half likely rounds
  obtain ⟨rate₁, rate₂⟩ := rates q (Nat.one_le_cast.2 pos)
  have failure : failureBound q n g p ≤ 2 * p * (2 * (A * q ^ (-c)) ^ 1) :=
    mul_le_mul_of_nonneg_left (series_le (by unfold failureRate; positivity) rate₁ half p2 (by positivity)) (by positivity)
  have bias : biasBound q n g p m ≤ 4 ^ m * (2 * (A * q ^ (-c)) ^ 2) :=
    mul_le_mul_of_nonneg_left (series_le (by unfold biasRate; positivity) rate₂ half m1 (by positivity)) (by positivity)
  refine ⟨⟨hn, g0, (Nat.cast_le (α := ℝ)).1 (by push_cast; linarith), rounds, by linarith⟩, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left failure m.cast_nonneg, (by positivity : 0 ≤ 2 ^ m * A * (q : ℝ) ^ (-c))]
  · calc _ ≤ 4 ^ m * (4 * (A * q ^ (-c)) ^ 2) := bias.trans (by gcongr; norm_num)
      _ = ((0 + 2 * 2 ^ m * A) * q ^ (-c)) ^ 2 := by rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
      _ ≤ _ := by gcongr; positivity

theorem contracting_eq_pi (b n r : ℕ) :
    contracting b n r = (Law.pi fun _ : Fin r => unif (Table (Word b) n)).map (network contractingRound) := by
  rw [contracting, unif_fun]

theorem eventually_words {P : ℝ → Prop} (h : ∀ᶠ q : ℕ in atTop, P q) : ∀ᶠ b : ℕ in atTop, P (2 ^ b) :=
  ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually h).mono fun _ h => by simpa using h

end Contracting

open Contracting

theorem contracting_security : ContractingSecurity := by
  intro n g c hg hn hc
  let p := 2 + ⌈(4 + c) / (g - 2)⌉₊
  let m := ⌈((n + 1 : ℕ) + 1 + g + c) * ((n + 1 : ℕ) - 1 + 2 * g) / g ^ 2⌉₊
  have g0 : 0 < g := by linarith
  have hp : 4 + c ≤ (p - 2) * (g - 2) := (div_le_iff₀ (sub_pos.2 hg)).1 (by simpa [p] using Nat.le_ceil ((4 + c) / (g - 2)))
  have hm : n + 2 + g + c ≤ share n g * m * g := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by unfold share; positivity)) g0.le)
    unfold share
    push_cast
    field_simp
    ring
  have m0 : 0 < m := Nat.ceil_pos.2 (by rw [Nat.cast_succ, add_sub_cancel_right]; positivity)
  rw [show contractingRounds (n + 1) g c = m * subnetworkRounds n p from rfl]
  clear_value p m
  obtain ⟨C, hC, small⟩ := bounds_small (Nat.cast_pos.1 (g0.trans hn)) hg hc hp hm
  refine ⟨2 * C + C ^ 2, ?_⟩
  filter_upwards [eventually_words (P := fun q =>
    Admissible q n g p ∧ m * failureBound q n g p ≤ C * q ^ (-c) ∧ biasBound q n g p m ≤ (C * q ^ (-c)) ^ 2) small]
  intro b ⟨admissible, failure, bias⟩ q D r tables indep
  have words : Fintype.card (Word b) = q := by simp [q]
  have spare : 0 ≤ C ^ 2 * q ^ (-c) := by positivity
  constructor <;> intro hr
  · exact (admissible.resists words m0 hr indep (by positivity) bias).mono le_rfl (by linarith)
  -- Two networks with small sums of biases, one after the other, are dominated by an exactly independent permutation.
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (by omega : m * subnetworkRounds n p ≤ r)
  obtain ⟨good₁, pos₁, likely₁, bias₁⟩ := admissible.several_subnetworks words m0 le_rfl fun i => indep (Fin.castAdd s i)
  obtain ⟨good₂, pos₂, likely₂, bias₂⟩ := admissible.several_subnetworks (r := s) words m0 (by omega) fun i => indep (Fin.natAdd _ i)
  obtain ⟨good, -, likely, eq⟩ := exists_good_of_parts contractingRound tables pos₁ pos₂ likely₁ likely₂
  obtain ⟨ν, independent, dominates⟩ := bias₁.exists_wiseIndependent bias₂
  refine ⟨good, ν, by linarith, independent, fun σ => eq ▸ (dominates σ).trans (mul_le_mul_of_nonneg_right ?_ (ν.mass_nonneg σ))⟩
  rw [show q ^ (-2 * c) = (q ^ (-c)) ^ 2 by rw [sq, ← rpow_add (by positivity)]; congr 1; ring]
  linarith [(by positivity : 0 ≤ C * (q ^ (-c)) ^ 2)]

/-- The paper's count of `(74 + o(1)) / ε³` rounds, for its choice of the parameters in Theorem 7.2. -/
theorem contractingRounds_le {ε : ℝ} (hε : 0 < ε) (small : ε ≤ 1 / 5000) : contractingRounds ⌈11 / (2 * ε)⌉₊ (9 / 2) 1 ≤ 74 / ε ^ 3 := by
  have large : 5000 ≤ 1 / ε := (le_one_div hε (by norm_num)).1 small
  rw [show 11 / (2 * ε) = 11 / 2 * (1 / ε) by field_simp, show 74 / ε ^ 3 = 74 * (1 / ε) ^ 3 by field_simp]
  generalize 1 / ε = u at large
  have u_pos : 0 < u := by linarith
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 (by positivity : 0 < 11 / 2 * u)).ne'
  have few : n < 11 / 2 * u := Nat.lt_ceil.1 (by omega)
  calc _ = ⌈(n + 15 / 2 : ℝ) * (n + 9) / (9 / 2) ^ 2⌉₊ * (9 * n + 1 : ℝ) := by
        have p : ⌈(4 + 1 : ℝ) / (9 / 2 - 2)⌉₊ = 2 := by norm_num
        simp only [hn, contractingRounds, p, Nat.succ_sub_one]
        push_cast
        exact congrArg₂ (fun x y : ℝ => ⌈x⌉₊ * y) (by ring) (by ring)
    _ ≤ ((11 / 2 * u + 15 / 2) * (11 / 2 * u + 9) / (9 / 2) ^ 2 + 1) * (9 * (11 / 2 * u) + 1) :=
        mul_le_mul ((Nat.ceil_lt_add_one (by positivity)).le.trans (by gcongr)) (by linarith) (by positivity) (by positivity)
    _ ≤ 74 * u ^ 3 := by
        ring_nf
        linarith [mul_le_mul_of_nonneg_left large u_pos.le, mul_le_mul_of_nonneg_left large (sq_nonneg u)]

/-- Take `g = 5`, `c = 2` and more than `6 / ε` words. -/
theorem almost_the_whole_codebook : AlmostTheWholeCodebook := by
  intro ε hε hε1
  obtain ⟨n, six, few, many⟩ : ∃ n : ℕ, (6 : ℝ) ≤ n ∧ n ≤ 6 / ε ∧ 6 / ε < n + 1 :=
    ⟨⌊6 / ε⌋₊, mod_cast Nat.le_floor (n := 6) ((le_div_iff₀ hε).2 (by push_cast; linarith)), Nat.floor_le (by positivity),
      Nat.lt_floor_add_one _⟩
  have rounds : contractingRounds (n + 1) 5 2 ≤ 1000 / ε ^ 3 :=
    calc (contractingRounds (n + 1) 5 2 : ℝ) = ⌈(n + 9 : ℝ) * (n + 10) / 25⌉₊ * (9 * n + 1) := by
          have p : ⌈(4 + 2 : ℝ) / (5 - 2)⌉₊ = 2 := by norm_num
          simp only [contractingRounds, p, Nat.add_sub_cancel]
          push_cast
          exact congrArg₂ (fun x y : ℝ => ⌈x⌉₊ * y) (by ring) (by ring)
      _ ≤ n ^ 2 / 3 * (10 * n) :=
          mul_le_mul ((Nat.ceil_lt_add_one (by positivity)).le.trans (by nlinarith)) (by linarith) (by positivity) (by positivity)
      _ ≤ (6 / ε) ^ 2 / 3 * (10 * (6 / ε)) := by gcongr
      _ = 720 / ε ^ 3 := by ring
      _ ≤ 1000 / ε ^ 3 := by gcongr; norm_num
  have queries {x y : ℝ} (h : x < y) (hy : 0 < y) : ∀ᶠ b : ℕ in atTop, ((2 : ℝ) ^ b) ^ x ≤ ⌊((2 : ℝ) ^ b) ^ y⌋₊ / 2 :=
    eventually_words (P := fun q => q ^ x ≤ ⌊q ^ y⌋₊ / 2) (by growth)
  obtain ⟨C, secure⟩ := contracting_security n 5 2 (by norm_num) (by linarith) two_pos
  refine ⟨n, few, ?_⟩
  filter_upwards [secure, eventually_words (P := fun q => C * q ^ (-2 : ℝ) ≤ 1 / q) (by growth),
    queries (x := (n + 1 : ℕ) * (1 - ε)) (y := n - 5) (by push_cast; linarith [(div_lt_iff₀ hε).1 many]) (by linarith)]
    with b secure advantage queries r hr
  rw [rpow_mul (by positivity), rpow_natCast] at queries
  rw [contracting_eq_pi]
  exact ((secure r _ fun _ => Law.kWiseUniform_unif _).1 (Nat.cast_le.1 (rounds.trans hr))).mono queries advantage

end FeistelBeyondBirthday
