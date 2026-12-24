import DualDistance.Statements
import Shared.Cryptography.Indist
import Shared.Cryptography.Noise.Rates
import Shared.LinearAlgebra.GrowthTactic

/-!
# Nearby noise rates

If the rates `η` and `η + 1/M` look alike, then so do any two later steps on the way to the rate one half, since the
same extra noise can be added to both. So the rate `η` looks like the rate one half. Ishai et al. take this lemma from
Alekhnovich and from Applebaum, Ishai and Kushilevitz.
-/

namespace DualDistance
open Complexity Cryptography Filter Matrix Shared

/-- Flipping a bit at rate `p` and then at rate `q` multiplies the biases `1 - 2p` and `1 - 2q`. -/
theorem bernoulliBits_add (M : ℕ) {p q : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    bernoulliBits (Fin M) (p + q * (1 - 2 * p)) =
      (bernoulliBits (Fin M) q).bind fun d => (bernoulliBits (Fin M) p).map (· + d) := by
  have bit : bernoulliBit (p + q * (1 - 2 * p)) = (bernoulliBit q).bind fun d => (bernoulliBit p).map (· + d) :=
    Law.ext' fun φ => by
      rw [ex_bernoulliBit (by nlinarith) (by nlinarith)]
      simp only [Law.ex_bind, Law.ex_map, ex_bernoulliBit p0 p1, ex_bernoulliBit q0 q1, add_zero, zero_add,
        show (1 + 1 : F2) = 0 from rfl]
      ring
  simp only [bernoulliBits, bit, Law.iid, Law.pi_bind, Law.pi_map]
  rfl

namespace System
variable (S : System) {s : ℕ} {ε : ℝ}

/-- Adding the same noise to two rates does not help to tell them apart. -/
theorem indist_more_noise {p p' q : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (p0' : 0 ≤ p') (p1' : p' ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (h : (S.noisy p).sample ≈[s, ε] (S.noisy p').sample) :
    (S.noisy (p + q * (1 - 2 * p))).sample ≈[s, ε] (S.noisy (p' + q * (1 - 2 * p'))).sample := by
  have more {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) : (S.noisy (p + q * (1 - 2 * p))).sample =
      (bernoulliBits (Fin S.M) q).bind fun d => (S.noisy p).sample.map fun y => (y.1, y.2 + d) := Law.ext' fun φ => by
    simp only [NoisyEquations.sample, NoisyEquations.planted, noisy, bernoulliBits_add S.M p0 p1 q0 q1, Law.ex_bind,
      Law.ex_map, Law.ex_pure, Law.ex_comm _ (bernoulliBits (Fin S.M) q), add_assoc]
  rw [more p0 p1, more p0' p1']
  exact Indist.bind _ fun d => h.map_shift (by fun_prop)

/-- Nearby rates are statistically close. -/
theorem close_noisy (p q : ℝ) : Close (S.M * |p - q|) (S.noisy p).sample (S.noisy q).sample := by
  have := Noise.close_bernoulli (Fin S.M) p q
  rw [Fintype.card_fin] at this
  exact Close.map (Close.bind _ fun A => Close.bind _ fun s => this.map _) _

/-- The law of `A s` with noise. -/
noncomputable def noisyWord (η : ℝ) : Law (Str S.M) :=
  (unif (Str S.N)).bind fun s => (bernoulliBits (Fin S.M) η).map (S.A *ᵥ s + ·)

theorem noisyWord_half : S.noisyWord (1 / 2) = unif (Str S.M) := by
  have shift (c : Str S.M) : (unif (Str S.M)).map (c + ·) = unif _ := law_add_left c
  simp only [noisyWord, bernoulli_half, shift, Law.bind_const]

theorem sample_half : (S.noisy (1 / 2)).sample = (S.noisy (1 / 2)).matrix.prod (unif _) :=
  congrArg (Law.map · fun y => (S.A, y)) S.noisyWord_half

/-- If the rates `η` and `η + 1/M` look alike, then `M²` such steps lead close to the rate one half. -/
theorem decisionHard_of_nearby {η : ℝ} (h₀ : 0 ≤ η) (hM : 0 < S.M) (half : η + 1 / S.M ≤ 1 / 2)
    (h : (S.noisy η).sample ≈[s, ε] (S.noisy (η + 1 / S.M)).sample) :
    (S.noisy η).DecisionHard s ((S.M ^ 2 : ℕ) * ε + 1 / 4) := by
  have pos : (0 : ℝ) < S.M := Nat.cast_pos.2 hM
  have step : (0 : ℝ) < 1 / S.M := by positivity
  set b := 1 - 2 * η with hb
  have b0 : 0 < b := by linarith
  -- Each step multiplies the bias by θ.
  set θ := 1 - 2 / S.M / b with hθ
  have shrink : b * θ = 1 - 2 * (η + 1 / S.M) := by rw [hθ, mul_sub, mul_div_cancel₀ _ b0.ne', hb]; ring
  have θ0 : 0 ≤ θ := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ b * θ) b0
  have θ1 : θ ≤ 1 - 2 / S.M := by
    have : 2 / S.M ≤ 2 / S.M / b := le_div_self (by positivity) b0 (by linarith)
    linarith
  have two : (0 : ℝ) < 2 / S.M := by positivity
  have chain := Indist.chain (s := s) (ε := ε) (n := S.M ^ 2)
    (H := fun i => (S.noisy ((1 - b * θ ^ i) / 2)).sample) fun i _ => by
      have le : θ ^ i ≤ 1 := pow_le_one₀ θ0 (by linarith)
      have := S.indist_more_noise (q := (1 - θ ^ i) / 2) h₀ (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith [pow_nonneg θ0 i]) h
      convert this using 3
      · rw [hb]; ring
      · rw [pow_succ', ← mul_assoc, shrink]; ring
  have small : S.M * |(1 - b * θ ^ S.M ^ 2) / 2 - 1 / 2| ≤ 1 / 4 := by
    have power := pow_nonneg θ0 (S.M ^ 2)
    have bernoulli : θ ^ S.M ^ 2 * (1 + (S.M ^ 2 : ℕ) * (2 / S.M)) ≤ 1 :=
      calc _ ≤ θ ^ S.M ^ 2 * (1 + 2 / S.M) ^ S.M ^ 2 := by gcongr; exact one_add_mul_le_pow (by linarith) _
        _ = (θ * (1 + 2 / S.M)) ^ S.M ^ 2 := (mul_pow ..).symm
        _ ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith)
    rw [show ((S.M ^ 2 : ℕ) : ℝ) * (2 / S.M) = 2 * S.M by push_cast; field_simp] at bernoulli
    rw [abs_of_nonpos (by nlinarith)]
    nlinarith [mul_nonneg pos.le power, mul_nonneg h₀ (mul_nonneg pos.le power)]
  have start : (1 - b * θ ^ 0) / 2 = η := by rw [hb]; ring
  simp only [start] at chain
  exact chain.trans (S.sample_half ▸ ((S.close_noisy _ _).mono small).indist)

end System

/-- If nearby rates look alike, then noisy XOR is hard. -/
theorem NearbyRatesHard.weaklyHard {S : ℕ → System} {k : ℕ} {η : ℝ} (h : NearbyRatesHard S η) (sparse : Sparse S k)
    (h₀ : 0 ≤ η) (half : η < 1 / 2) : WeaklyHard S η := by
  intro size ⟨e, he⟩
  obtain ⟨a, ha⟩ := sparse.polyBounded
  have large : ∀ᶠ M : ℕ in atTop, 0 < M ∧ η + 1 / M ≤ 1 / 2 := (eventually_gt_atTop 0).and <|
    (tendsto_one_div_atTop_nhds_zero_nat.eventually_le_const (sub_pos.2 half)).mono fun _ _ => by linarith
  obtain ⟨c, hc⟩ : ∃ c, ∀ᶠ n : ℕ in atTop, (n ^ a + a) ^ e + e ≤ n ^ c ∧ 4 * (n ^ a + a) ^ 2 ≤ n ^ c :=
    ⟨(a + 1) * (e + 2) + 1, by growth⟩
  refine ⟨1 / 2, by norm_num, Eventually.frequently ?_⟩
  filter_upwards [h c, hc, (tendsto_atTop_mono sparse.grows tendsto_id).eventually large, eventually_gt_atTop 0]
    with n near ⟨big, few⟩ ⟨pos, room⟩ hn
  refine ((S n).decisionHard_of_nearby h₀ pos room near).mono
    ((he _).trans (le_trans (by gcongr; exact ha n) big)) ?_
  have : 4 * (S n).M ^ 2 ≤ n ^ c := le_trans (by gcongr; exact ha n) few
  have power : (0 : ℝ) < (n ^ c : ℕ) := by positivity
  have : ((S n).M ^ 2 : ℕ) * (1 / (n ^ c : ℕ) : ℝ) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ power four_pos, one_mul, mul_comm]
    exact_mod_cast this
  linarith

end DualDistance
