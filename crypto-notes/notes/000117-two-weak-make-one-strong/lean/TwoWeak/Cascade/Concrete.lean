import TwoWeak.Cascade.HardCore
import TwoWeak.Cascade.Mixing
import TwoWeak.Cascade.TwoFactors
import TwoWeak.Circuits.Ciphers
import TwoWeak.Models.Unbounded
import TwoWeak.Shuffle.Simulation
import TwoWeak.Statements.Concrete

/-!
# The concrete bound for a plain cascade (Theorem 10.1)

The family `ν` is the shuffle of Lemma 8.8, which the queries of the reduction cannot tell from a uniform permutation. By the
hard-core lemma, each factor is replaceable by a dense part of `ν`. By the mixing lemma, two such parts look uniform together.

The theorem is proved for circuits that may have an error of `|δ|` per gate, since those of an efficient family do.
-/

noncomputable section
namespace TwoWeak
open Equiv

namespace Cascade
variable {sides : Sides} {n s Q m c c' k S : ℕ} {δ ε : ℝ} {ν : Law (Perm (Block n))} {p : Perm (Block n) → ℝ}

/-- How closely `ν` simulates a uniform permutation: to within `1/N³`. -/
def accuracy (n : ℕ) : ℝ := 1 / (2 ^ n) ^ 3

theorem eight_le (large : 3 ≤ n) : (8 : ℝ) ≤ 2 ^ n := (pow_le_pow_right₀ one_le_two large).trans' (by norm_num)

/-- The errors of simulating and of mixing add up to at most `2/√N`. -/
theorem errors_le (large : 3 ≤ n) : 3 * accuracy n + 1 / √(2 ^ n - 1) ≤ 2 * (1 / √(2 ^ n)) := by
  have eight := eight_le large
  rw [accuracy]
  generalize (2 : ℝ) ^ n = N at *
  have pos : 0 < N := by linarith
  have simulating : 6 * √N ≤ N ^ 3 :=
    calc 6 * √N ≤ N ^ 2 * N := by gcongr; exacts [by nlinarith, Real.sqrt_le_iff.2 ⟨pos.le, by nlinarith⟩]
      _ = _ := by ring
  have mixing : 2 / 3 * √N ≤ √(N - 1) := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt pos.le]; linarith)
  calc _ ≤ 3 * (1 / (6 * √N)) + 1 / (2 / 3 * √N) := by gcongr
    _ = _ := by field_simp; ring

/-- The mixing lemma, for the acceptance probability of a distinguisher. -/
theorem mixes (large : 3 ≤ n) (few : 2 * Q < 2 ^ n) (nonneg : 0 ≤ ε) (lt_one : ε < 1)
    (fools : FoolsDegree (2 * (2 * Q)) (accuracy n) ν) (test : (permutationAccess sides n).IsTest s Q p) :
    Mixes p ((unif _).ex p) ε ((accuracy n + 1 / √(2 ^ n - 1)) / (1 - ε)) ν := by
  have range := test.mem_Icc (hasUnitaryOracles_permutationAccess sides n)
  have degree := test.degreeIn_permutation
  have eight := eight_le large
  have density : 0 < 1 - ε := sub_pos.2 lt_one
  have small : 0 ≤ accuracy n := by rw [accuracy]; positivity
  refine ⟨range, fun u v => ?_, fun dense₁ dense₂ u v w => ?_⟩
  · have simulates := le_of_abs_le (fools.mono (by omega) _ (Shuffle.degreeIn_mul_mul degree u v) fun _ => range _)
    rw [isInvariantMean_unif.invariant continuous_of_discreteTopology] at simulates
    exact sub_le_iff_le_add'.1 <| simulates.trans <|
      (le_add_of_nonneg_right (by positivity)).trans (le_div_self (by positivity) density (by linarith))
  · have card : Fintype.card (Block n) = 2 ^ n := by simp
    have even : 2 ^ 3 ∣ 2 ^ n := pow_dvd_pow 2 large
    have accurate : accuracy n * (2 ^ n - 1) ^ 2 ≤ 1 / 8 := by
      rw [accuracy, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right eight (sq_nonneg (2 ^ n))]
    have mixing := le_of_abs_le <| dense_product_mixes (by omega) (by omega) fools (by simpa using accurate) density
      (by linarith) dense₁ dense₂ degree range u v w
    rw [card, Nat.cast_pow, Nat.cast_ofNat, mul_comm (1 - ε), ← div_div] at mixing
    exact sub_le_iff_le_add'.1 (mixing.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left small) density.le))

/-- The size of a distinguisher after words of size `S` have been built into it on both sides of the oracle. -/
def wiredSize (s Q S : ℕ) : ℕ := s + Q * (overhead * S)

/-- The hard-core lemma, for a distinguisher with the other factors built into it. -/
theorem isReplaceable {μ : Law (Perm (Block n))} (pos : 0 < s) (runs : 0 < k) (nonneg : 0 ≤ ε) (lt_one : ε < 1)
    (fools : FoolsDegree (2 * (k * (2 * Q))) (accuracy n) ν) (test : (permutationAccess sides n).IsTest s Q p)
    (weak : (permutationAccess sides n).Pseudorandom (overhead * k * wiredSize s Q S) (k * (2 * Q)) ε μ) :
    IsReplaceable (permutationAccess sides n) δ S p ε ((1 / √k + accuracy n) / (1 - ε) + 2 * (wiredSize s Q S * |δ|)) ν μ := by
  have unitary := hasUnitaryOracles_permutationAccess sides n
  have strong {size : ℕ} : (permutationAccess sides n).Pseudorandom size (k * (2 * Q)) (accuracy n) ν := fun t test => by
    rw [Access.advantage, permutationAccess_mean]
    exact fools t test.degreeIn_permutation (test.mem_Icc unitary)
  obtain ⟨μ', ν', dense, dense', alike⟩ := hard_core_lemma unitary runs weak strong (Nat.add_pos_left pos _) nonneg lt_one
  refine ⟨μ', ν', dense, dense', fun u w left right => ?_⟩
  obtain ⟨t, wired, close⟩ : Access.IsNearTest _ δ (wiredSize s Q S) _ _ :=
    test.wire (allowsWiring_permutationAccess sides n) left right
  linarith [alike t wired, neg_le_of_abs_le (μ'.abs_ex_sub_le_const close), le_of_abs_le (ν'.abs_ex_sub_le_const close)]

/-- Theorem 10.1 in one direction, with the sizes written out. -/
theorem ex_cascade_le {μ : ℕ → Law (Perm (Block n))} (large : 3 ≤ n) (pos : 0 < s) (few : 2 * Q < 2 ^ n) (some : 0 < m)
    (runs : 0 < k) (nonneg : 0 ≤ ε) (lt_one : ε < 1) (fools : FoolsDegree (2 * (k * (2 * Q))) (accuracy n) ν)
    (simulated : ∀ x ∈ ν.support, (permutationAccess sides n).IsWord δ c' x)
    (members : ∀ j < m, ∀ π ∈ (μ j).support, (permutationAccess sides n).IsWord δ c π)
    (weak : ∀ j < m, (permutationAccess sides n).Pseudorandom (overhead * k * wiredSize s Q (m * c + c')) (k * (2 * Q)) ε (μ j))
    (test : (permutationAccess sides n).IsTest s Q p) :
    ((factors μ m).map List.prod).ex p - (unif _).ex p ≤
      cascadeBound m ε + 2 / (1 - ε) * (1 / √k + 1 / √(2 ^ n)) + 4 * wiredSize s Q (m * c + c') * |δ| := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 some
  have density : 0 < 1 - ε := sub_pos.2 lt_one
  have bound := before_any_good_factor nonneg lt_one (by rw [accuracy]; positivity)
    (mixes large few nonneg lt_one (fools.mono (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ runs))) test) simulated members
    (fun j lt => isReplaceable pos runs nonneg lt_one fools test (weak j lt)) (i := 0) .one (by omega)
  have errors := mul_le_mul_of_nonneg_right (errors_le large) (inv_pos.2 density).le
  simp only [one_mul, Law.ex_map, div_eq_mul_inv _ (1 - ε)] at bound ⊢
  linarith

/-- The size `S` in Theorem 10.1. -/
def reductionSize (n s Q m c k : ℕ) : ℕ := 10 ^ 9 * k * (s + Q * m * c + 10 ^ 9 * Q * (2 * k * Q) * n ^ 7)

/-- It has room for `k` runs of the distinguisher or its negation, with `m` factors and a member of `ν` built in. -/
theorem le_reductionSize (pos : 0 < s) :
    4 * (overhead * k * wiredSize (s + 1) Q (m * c + 10 ^ 9 * (k * (2 * Q)) * n ^ 7)) ≤ reductionSize n s Q m c k := by
  have wired (S : ℕ) : wiredSize (s + 1) Q S ≤ 2 * overhead * (s + Q * S) := by
    rw [wiredSize]
    linarith [Nat.le_mul_of_pos_left s overhead_pos, Nat.zero_le (Q * (overhead * S))]
  calc _ ≤ 4 * (overhead * k * _) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (wired _))
    _ = 8 * overhead ^ 2 * k * (s + Q * m * c + 10 ^ 9 * Q * (2 * k * Q) * n ^ 7) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right k (by rw [overhead_sq]; norm_num))

/-- Theorem 10.1 for circuits with errors. -/
theorem advantage_cascade_le : ∀ sides (n s Q m c k : ℕ) (μ : ℕ → Law (Perm (Block n))) (δ ε : ℝ) p,
    3 ≤ n → 0 < s → 0 < Q → 2 * Q < 2 ^ n → 0 < m → 0 < k → 0 ≤ ε → ε < 1 →
    (∀ j < m, ∀ π ∈ (μ j).support, (permutationAccess sides n).IsWord δ c π) →
    (∀ j < m, (permutationAccess sides n).Pseudorandom (reductionSize n s Q m c k) (2 * k * Q) ε (μ j)) →
    (permutationAccess sides n).IsTest s Q p →
    (permutationAccess sides n).advantage ((factors μ m).map List.prod) p ≤
      cascadeBound m ε + 2 / (1 - ε) * (1 / √k + 1 / √(2 ^ n)) + reductionSize n s Q m c k * |δ| := by
  intro sides n s Q m c k μ δ ε p large pos queries few some runs nonneg lt_one members weak test
  obtain ⟨ν, simulated, fools⟩ := Shuffle.exists_simulator (by omega) (Shuffle.rounds_le_two_pow large)
    (Shuffle.simulatorSize_le_of_cube (Q := k * (2 * Q)) large (Nat.mul_pos runs (by omega)))
  let c' := 10 ^ 9 * (k * (2 * Q)) * n ^ 7
  have size : 4 * (overhead * k * wiredSize (s + 1) Q (m * c + c')) ≤ _ := le_reductionSize pos
  generalize reductionSize n s Q m c k = S at *
  -- The bound in one direction is applied to the distinguisher and to its negation.
  have one_direction {p} (test : (permutationAccess sides n).IsTest (s + 1) Q p) :=
    ex_cascade_le (s := s + 1) (c' := c') large s.succ_pos few some runs nonneg lt_one (by rwa [accuracy, ← pow_mul])
      ((simulated sides).isWord (by positivity)) members
      (fun j lt t test => weak j lt t (test.mono (by omega) (by linarith))) test
  have above := one_direction (test.mono s.le_succ le_rfl)
  have below := one_direction (test.one_sub (hasUnitaryOracles_permutationAccess sides n))
  have error : 4 * wiredSize (s + 1) Q (m * c + c') * |δ| ≤ S * |δ| := by
    gcongr ?_ * _
    exact_mod_cast size.trans' (Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ (Nat.mul_pos overhead_pos runs)))
  simp only [Law.ex_sub, Law.ex_const] at below
  rw [Access.advantage, permutationAccess_mean, abs_le]
  constructor <;> linarith

end Cascade

/-- **Theorem 10.1.** -/
theorem concrete_plain_cascade : ConcretePlainCascade :=
  fun sides n s Q m c k μ ε p large pos queries few some size runs nonneg lt_one circuits weak test => by
  simpa only [abs_zero, mul_zero, add_zero] using Cascade.advantage_cascade_le sides n s Q m c k μ 0 ε p large pos queries few
    some runs nonneg lt_one (fun j lt => (circuits j lt).isWord size) weak test

/-- Every permutation has a circuit, and so has every distinguisher. -/
theorem statistical_plain_cascade : StatisticalPlainCascade := by
  intro sides n Q m k μ ε large queries few some runs nonneg lt_one O weak
  have unitary := hasUnitaryOracles_permutationAccess sides n
  have unbounded := Models.pseudorandom_iff_secure unitary (permutationAccess_mean sides n)
  obtain ⟨c, size, circuits⟩ := Models.exists_hasCircuitSize unitary .univ
  exact (unbounded ..).1 fun s p test => concrete_plain_cascade sides n s Q m c k μ ε p large test.size_pos queries few some size
    runs nonneg lt_one (fun j _ => circuits _ (Finset.subset_univ _)) (fun j lt => (unbounded ..).2 (weak j lt) _) test

end TwoWeak
