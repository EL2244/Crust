import NearLinearGoldreich.Definitions

/-! # The hypotheses of Theorem 1.1 are cases of the two assumptions -/

namespace NearLinearGoldreich
open Filter Complexity Cryptography
open Real (logb)
open ThreeXors.Paper (AtPowersOfTwo HardToInvert)

variable {ξ η : ℝ} {k v : ℕ} {m : ℕ → ℕ}

theorem at_two_pow {claim : ℕ → Prop} (h : ∀ᶠ n in atTop, claim n) : ∀ᶠ v : ℕ in atTop, claim (2 ^ v) :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually h

theorem hard_at_two_pow {claim : ∀ (n : ℕ) [NeZero n], ℕ → Prop} (h : AtPowersOfTwo QuasiPolynomially claim) (A : ℕ) :
    ∀ᶠ v : ℕ in atTop, claim (2 ^ v) (2 ^ v ^ A) :=
  (at_two_pow (h A)).mono fun v hard => by simpa only [Nat.log_pow one_lt_two] using hard v rfl

/-- For n = 2^v and ε = 1/(log n)^ξ, the number M(v) is at most n^(1 + ε), and more than half of it. -/
theorem outputs_rounds_down (ξ : ℝ) (pos : 0 < v) :
    ((2 : ℝ) ^ v) ^ (1 + 1 / (v : ℝ) ^ ξ) ∈ Set.Ico (outputs ξ v : ℝ) (2 * outputs ξ v) := by
  have exponent : v * (1 + 1 / (v : ℝ) ^ ξ) = v + (v : ℝ) ^ (1 - ξ) := by
    rw [Real.rpow_sub (by positivity), Real.rpow_one]
    ring
  rw [← Real.rpow_natCast_mul zero_le_two, exponent, outputs, Nat.cast_pow, Nat.cast_ofNat, ← pow_succ', ← Real.rpow_natCast,
    ← Real.rpow_natCast, Set.mem_Ico, Real.rpow_le_rpow_left_iff one_lt_two, Real.rpow_lt_rpow_left_iff one_lt_two]
  push_cast
  exact ⟨by linarith [Nat.floor_le (show 0 ≤ (v : ℝ) ^ (1 - ξ) by positivity)],
    by linarith [Nat.lt_floor_add_one ((v : ℝ) ^ (1 - ξ))]⟩

theorem HasStretch.outputs_le (h : HasStretch (fun n => 1 / logb 2 n ^ ξ) m) :
    ∀ᶠ v : ℕ in atTop, m (2 ^ v) ∈ Set.Icc (outputs ξ v) ((2 ^ v) ^ 2) := by
  filter_upwards [at_two_pow h, eventually_gt_atTop 0] with v ⟨many, few⟩ pos
  exact ⟨Nat.cast_le.1 ((outputs_rounds_down ξ pos).1.trans (by simpa [Real.logb_pow] using many)), few⟩

theorem assumption_of_predicate (stretch : HasStretch (fun n => 1 / logb 2 n ^ ξ) m) {P : Str k → F2}
    (hard : HardToInvert P m QuasiPolynomially) : LocalFunctionAssumption ξ :=
  ⟨k, fun _ => k, fun v => m (2 ^ v), fun _ => P, stretch.outputs_le.mono fun _ range => ⟨range, le_max_left ..⟩,
    hard_at_two_pow hard⟩

theorem assumption_of_constant_noise (hξ : 0 < ξ) (stretch : HasStretch (fun n => 1 / logb 2 n ^ ξ) m) (pos : 0 < k)
    (nonneg : 0 ≤ η) (half : η < 1 / 2) (hard : HardToFindKey k η m QuasiPolynomially) : SparseLpnAssumption ξ := by
  refine ⟨1, fun _ => k, fun v => m (2 ^ v), fun _ => η, ?_, hard_at_two_pow hard⟩
  have falls := (tendsto_rpow_neg_atTop (show 0 < ξ / 4 by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [stretch.outputs_le, eventually_ge_atTop k, falls.eventually_le_const (show 0 < 1 - 2 * η by linarith)]
    with v range large small
  exact ⟨range, ⟨pos, by rwa [pow_one]⟩, by rwa [neg_div], by linarith⟩

/-- If a stretch suffices, then so does any larger one. -/
theorem StretchSuffices.mono {ε ε' : ℕ → ℝ} (h : StretchSuffices ε) (le : ∀ᶠ n in atTop, ε n ≤ ε' n) : StretchSuffices ε' := by
  refine fun m stretch => h m ?_
  filter_upwards [stretch, le, eventually_ge_atTop 1] with n ⟨many, few⟩ le pos
  exact ⟨(Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 pos) (by linarith)).trans many, few⟩

end NearLinearGoldreich
