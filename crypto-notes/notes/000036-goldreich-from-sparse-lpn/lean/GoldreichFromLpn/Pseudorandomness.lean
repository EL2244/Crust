import GoldreichFromLpn.Consequences.Amplification
import GoldreichFromLpn.Reduction

/-!
# The generator is pseudorandom (Section 6)

A distinguisher for the generator, applied to the output of the reduction, is a distinguisher for sparse LPN.
-/

namespace GoldreichFromLpn
open Complexity Cryptography Filter Real Shared

variable {K C k r : ℕ} {P : Str K → F2} {σ δ γ : ℝ} {ε : ℕ → ℝ}

/-- The reduction as a circuit. The number of outputs is wired in, and so is the noise rate, rounded to `n` binary
digits. -/
theorem ReducesTo.pseudorandom (h : ReducesTo k r P C) {m : ℕ → ℕ} {η : ℕ → ℝ} (hm : PolyBounded m)
    (range : ∀ᶠ n in atTop, n ≤ m n ∧ 0 ≤ η n ∧ η n ≤ 1 / C) (hard : SparseLpnHard k (fun n => C * m n) η ε) :
    GoldreichPseudorandom P m fun n =>
      ε n + (C * m n / 2 ^ n + 2 * (C * m n * η n ^ (r + 1) + 3 * n * exp (-m n / n))) := by
  obtain ⟨A, efficient, correct⟩ := h
  obtain ⟨digits, hdigits⟩ : ∃ digits : ∀ n, Str (n + 1), ∀ n, digits n = bin (n + 1) ⌊η n * 2 ^ n⌋₊ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨size, polynomial, circuit⟩ := exists_hasRandomCirc
    (fun n => A n (m n) (num (digits n) / 2 ^ n)) (fun n => (m n, digits n))
    ((psize_of_polyBounded hm).pair (Bounded.psize (by polytime) digits)) fun e hn advice => by
      have : PTime e m := advice.fst
      have : BTime e fun n => num (digits n) := Noise.btime_num (by polytime) advice.snd
      have parameters : PTime e fun n => (n, m n, Binary.mk (num (digits n) / 2 ^ n : ℚ)) := by polytime
      exact ⟨efficient.call parameters.weaken .var, by polytime, by polytime, by polytime⟩
  intro c
  filter_upwards [hard.at_size ((PolyBounded.id.pow c).add polynomial), range, eventually_ge_atTop C]
    with n hard ⟨many, nonneg, small⟩ long _
  have one : η n ≤ 1 := small.trans (one_div (C : ℝ) ▸ Nat.cast_inv_le_one C)
  have rounded : (⌊η n * 2 ^ n⌋₊ / 2 ^ n : ℝ) = (num (digits n) / 2 ^ n : ℚ) := by
    have : ⌊η n * 2 ^ n⌋₊ ≤ 2 ^ n := Nat.floor_le_of_le (by push_cast; exact mul_le_of_le_one_left (by positivity) one)
    rw [hdigits, num_bin (this.trans_lt (Nat.pow_lt_pow_right one_lt_two n.lt_succ_self))]
    simp
  obtain ⟨low, below, near⟩ := rounded ▸ floor_div_spec nonneg n
  obtain ⟨real, uniform⟩ := correct n (m n) _ long many low (below.trans small)
  -- The generator is close to the reduction's output on sparse LPN, which looks like its output on uniform samples.
  have rounding := Close.bind (unif (Str n)) fun x => ((close_lpnSamples below x).bind_left _).trans (real x)
  refine ((rounding.symm.indist.trans (hard.bind_random (circuit n) le_rfl)).trans uniform.indist).mono le_rfl ?_
  have samples : (0 : ℝ) ≤ C * m n := by positivity
  have := mul_le_mul_of_nonneg_left near samples
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ low below (r + 1)) samples
  rw [Nat.cast_mul, div_eq_mul_one_div (C * m n : ℝ)]
  linarith

/-- At an inverse-polynomial noise rate, and for a large enough `r`, the loss is below `n ^ (-γ)`. -/
theorem loss_le (C : ℕ) (hσ : 1 < σ) (hr : σ + γ < δ * (r + 1)) : ∀ᶠ n : ℕ in atTop,
    C * ⌈(n : ℝ) ^ σ⌉₊ / 2 ^ n +
      2 * (C * ⌈(n : ℝ) ^ σ⌉₊ * ((n : ℝ) ^ (-δ)) ^ (r + 1) + 3 * n * exp (-⌈(n : ℝ) ^ σ⌉₊ / n)) ≤ (n : ℝ) ^ (-γ) := by
  have rounding : ∀ᶠ n : ℕ in atTop, (C * ⌈(n : ℝ) ^ σ⌉₊ / 2 ^ n : ℝ) ≤ (n : ℝ) ^ (-γ) / 5 := by growth
  have wrong : ∀ᶠ n : ℕ in atTop, C * ⌈(n : ℝ) ^ σ⌉₊ * (n : ℝ) ^ (-(δ * (r + 1))) ≤ (n : ℝ) ^ (-γ) / 5 := by
    generalize δ * (r + 1) = e at hr
    growth
  have supply : ∀ᶠ n : ℕ in atTop, 3 * n * exp (-(⌈(n : ℝ) ^ σ⌉₊ / n)) ≤ (n : ℝ) ^ (-γ) / 5 := by growth
  filter_upwards [rounding, wrong, supply] with n _ _ _
  rw [← rpow_natCast _ (r + 1), ← rpow_mul n.cast_nonneg, neg_mul, Nat.cast_add_one, neg_div]
  linarith

/-- **The main theorem, for the predicate of Section 4.** -/
theorem explicit_predicate_is_secure : ExplicitPredicateIsSecure := fun k hk r hr => by
  obtain ⟨C, large, reduces⟩ := reducesTo_predicate (k := k) (by omega) hr
  have pos : (0 : ℝ) < 1 / C := one_div_pos.2 (Nat.cast_pos.2 (by omega))
  refine ⟨C, by omega,
    fun σ hσ δ hδ γ _ tolerant ε hard => (reduces.pseudorandom (polyBounded_ceil_rpow σ) ?_ hard).mono ?_⟩
  · have small : ∀ᶠ n : ℕ in atTop, n ≤ ⌈(n : ℝ) ^ σ⌉₊ ∧ (n : ℝ) ^ (-δ) ≤ 1 / C := by
      generalize (1 / C : ℝ) = bound at pos
      growth
    exact small.mono fun n h => ⟨h.1, by positivity, h.2⟩
  · exact (loss_le C hσ tolerant).mono fun n => add_le_add le_rfl

theorem exists_tolerance (hδ : 0 < δ) (x : ℝ) : ∃ r : ℕ, 1 ≤ r ∧ x < δ * (r + 1) :=
  Eventually.exists (f := atTop) (by growth)

/-- **Theorem 3.3.** -/
theorem goldreich_from_sparse_lpn : GoldreichFromSparseLpn := fun k hk σ hσ δ hδ γ hγ => by
  obtain ⟨r, hr, tolerant⟩ := exists_tolerance hδ (σ + γ)
  obtain ⟨C, pos, secure⟩ := explicit_predicate_is_secure k hk r hr
  exact ⟨_, predicate k r, C, pos, secure σ hσ δ hδ γ hγ tolerant⟩

/-- **Corollary 3.4(a).** Amplify the hardness first, and then apply the main theorem. -/
theorem goldreich_from_weak_hardness : GoldreichFromWeakHardness := by
  rintro σ - ⟨k, hk, δ, hδ, ε, hε, hard⟩ σ' ⟨hσ', -⟩ γ ⟨hγ, small⟩
  obtain ⟨γ', above, below⟩ := exists_between small
  obtain ⟨r, hr, tolerant⟩ := exists_tolerance hδ (σ' + γ')
  obtain ⟨C, pos, secure⟩ := explicit_predicate_is_secure k hk r hr
  have amplified := hard.amplify hε (hγ.trans above) ((PolyBounded.const C).mul (polyBounded_ceil_rpow σ'))
    (polyBounded_ceil_rpow σ) (by growth)
  exact ⟨k, hk, r, hr, (secure σ' hσ' δ hδ γ' (hγ.trans above) tolerant _ amplified).mono (by growth)⟩

end GoldreichFromLpn
