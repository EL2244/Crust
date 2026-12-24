import OptimalRounds.LowMC.FourStates
import OptimalRounds.LowMC.Rounds.SizeOfTau
import OptimalRounds.LowMC.Rounds.TwoCopies
import OptimalRounds.Statements

/-!
# The structure of LowMC (Theorem 10.3)

* `LowMC/FourStates.lean`: the simplest bias, that four states have sum zero, survives a round with probability `β ^ g`.
* `LowMC/OneRound.lean`: no bias does much better. Between two random affine layers, the S-boxes shrink every one by the
  factor `τ`. This holds even for two copies of the cipher that share their matrices.
* `LowMC/Rounds/TwoCopies.lean`: so on average over public matrices, two independent keys collide hardly more often than
  two uniform permutations.
* `LowMC/Rounds/Collisions.lean`: and if collisions are that rare, then every single probability is nearly right.

This file applies Markov's inequality between the last two, and works out the numbers of rounds.
-/

noncomputable section
namespace OptimalRounds
open Equiv Function AESIndependence LowMC

/-- **Theorem 10.3(a).** -/
theorem lowMC_secret_matrices : LowMCSecretMatrices := fun L _ r _ hn range =>
  have norm := L.shrinksBias_secret hn range.add_two_le r
  ⟨norm, pointwise_of_norm (isRandomPerm_law fun key => L.encrypt_bijective key.1 key.2) L.card_block norm
    (pow_pos L.τ_pos r).le⟩

/-- **Theorem 10.3(b).** -/
theorem lowMC_public_matrices : LowMCPublicMatrices := by
  intro L t r s hn range
  have pos : 0 < t := two_pos.trans_le range.two_le
  have markov := forAllBut_squaredError_le (L.ex_squaredError_le hn pos range.add_two_le r)
  simp only [withMatrices_eq]
  refine ⟨(markov (2 * L.n * (t - 1) + 2 * s)).mono (le_of_eq ?_) fun M small => ?_,
    (markov (L.n * (t - 1) + 2 * s - 2)).mono (le_of_eq ?_) fun M small => ?_⟩
  · rw [← mul_assoc, ← Real.rpow_add two_pos]
    ring_nf
  · exact pointwise_of_entries L.card_block fun x y =>
      ((L.absorbsKeys M).entry_le L.card_block pos small x y).trans_eq (congrArg _ (by ring))
  · rw [← mul_assoc, ← Real.rpow_add two_pos]
    ring_nf
  · exact statistical_of_rows L.card_block fun x =>
      ((L.absorbsKeys M).row_le L.card_block pos small x).trans_eq (congrArg _ (by ring))

/-- **Theorem 10.3(c).** -/
theorem lowMC_key_schedule : LowMCKeySchedule := by
  intro L t r K s hn range
  have markov := forAllBut_squaredError_le
    (L.ex_squaredError_schedule_le hn (two_pos.trans_le range.two_le) range.add_two_le r K)
  simp only [withSchedule_eq]
  exact ⟨(markov _).mono le_rfl fun _ small =>
      pointwise_of_entries L.card_block fun x y => (entry_le_squaredError x y).trans small,
    (markov _).mono le_rfl fun _ small => statistical_of_rows L.card_block fun x => (row_le_squaredError x).trans small⟩

/-- **Theorem 10.3(d).** -/
theorem lowMC_lower_bounds : LowMCLowerBounds := by
  rintro L t r s M ⟨two_le, ht, s_pos⟩
  have lt_one : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos s_pos)
  exact ⟨fun close => L.rounds_ge (by omega) (by omega) lt_one (separation_of_pointwise close), fun K G close =>
    key_bits_ge L.card_block (by omega) (by omega) lt_one (separation_of_pointwise close) (by simp)⟩

/-- **Remark 10.4.** -/
theorem lowMC_size_of_tau : LowMCSizeOfTau := fun L hn => ⟨L.τ_lt hn, fun _ _ => L.le_norm (by omega)⟩

/-! ## Numbers of rounds

Suppose that a round is worth `γ` bits, that is, `τ ≤ 2 ^ (-γ)`. Secret matrices need about `n t` bits. Public
ones need twice as many for statistical closeness, and three times as many for pointwise closeness. -/

namespace LowMC

variable (L : LowMC) {t r : ℕ} {s γ : ℝ}

theorem τ_pow_le (worth : L.τ ≤ 2 ^ (-γ)) {bits : ℝ} (enough : bits ≤ γ * r) : L.τ ^ r ≤ 2 ^ (-bits) := by
  refine (pow_le_pow_left₀ L.τ_pos.le worth r).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

variable (hn : 24 ≤ L.n) (range : InRange L.n t s) (worth : L.τ ≤ 2 ^ (-γ))
include hn range worth

theorem secret_close (enough : L.n * t + s ≤ γ * r) : PointwiseClose (L.withSecretMatrices r) t (2 ^ (-s)) :=
  (lowMC_secret_matrices L t r s hn range).2 (L.τ_pow_le worth enough)

theorem public_statistically_close (enough : 2 * L.n * t + 3 * s ≤ γ * r) :
    ForAllBut (2 ^ (-s)) fun M : L.Matrices r => StatisticallyClose (L.withMatrices M) t (2 ^ (-s)) := by
  refine (lowMC_public_matrices L t r s hn range).2.mono ?_ fun _ => id
  refine (mul_le_mul_of_nonneg_left (L.τ_pow_le worth enough) (by positivity)).trans ?_
  rw [← Real.rpow_add two_pos]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [Nat.cast_nonneg (α := ℝ) L.n])

theorem public_close (enough : 3 * (L.n * (t - 1) + s) ≤ γ * r) :
    ForAllBut (2 ^ (-s)) fun M : L.Matrices r => PointwiseClose (L.withMatrices M) t (2 ^ (-s)) := by
  refine (lowMC_public_matrices L t r s hn range).1.mono ?_ fun _ => id
  refine (mul_le_mul_of_nonneg_left (L.τ_pow_le worth enough) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add two_pos]
  exact congrArg _ (by ring)

theorem schedule_close (enough : 3 * (L.n * t + s) ≤ γ * r) {K : ℕ} (long : 3 * L.n * t + 3 * s + 1 ≤ K) :
    ForAllBut (2 ^ (-s)) fun ((M, G) : L.Matrices r × L.Schedule r K) =>
      PointwiseClose (L.withSchedule M G) t (2 ^ (-s)) := by
  refine (lowMC_key_schedule L t r K s hn range).1.mono ?_ fun _ => id
  refine (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (L.τ_pow_le worth enough) (by positivity))) (by positivity)).trans ?_
  have halves : (2 : ℝ) ^ (-s) = 2 ^ (-s - 1) + 2 ^ (-s - 1) := by rw [Real.rpow_sub two_pos, Real.rpow_one, add_halves]
  have one_le : (1 : ℝ) ≤ L.n := Nat.one_le_cast.2 (by omega)
  rw [halves, mul_add]
  simp only [← Real.rpow_add two_pos]
  refine add_le_add ?_ ?_ <;> exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

end LowMC

/-- Let `q` S-boxes be worth `p` bits. Then any number `ρ > 3 q / p` of full layers is worth a whole block. -/
theorem roundsPerInput_of_worth {j : ℕ} {secret statistical pointwise : ℝ} (p q : ℕ) (ρ : ℝ) (q_pos : 0 < q)
    (sboxes : ((11 + 3 * j) / 32 : ℝ) ^ q ≤ 2⁻¹ ^ p) (half : (p / (3 * q) : ℝ) ≤ 1 / 2) (ρ_pos : 0 < ρ)
    (more : ρ⁻¹ < p / (3 * q)) (counts : ρ ≤ secret ∧ 2 * ρ ≤ statistical ∧ 3 * ρ ≤ pointwise) :
    RoundsPerInput j secret statistical pointwise := by
  obtain ⟨n₀, large⟩ := Filter.eventually_atTop.1 (τ_le_of_large_block more half)
  refine ⟨n₀ + 24, ?_⟩
  rintro L t r s full rfl hn range
  have worth := large L.n (by omega) L rfl full <| le_of_pow_le_pow_left₀ q_pos.ne' (by positivity) <|
    sboxes.trans_eq <| by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      exact congrArg _ (by field_simp)
  have n_pos : (0 : ℝ) < L.n := Nat.cast_pos.2 (by omega)
  have s_pos := range.pos
  have bits {k count s : ℝ} (le : k * ρ ≤ count) (enough : count * (t + s / L.n) ≤ r) (pos : 0 < s) :
      k * (L.n * t + s) ≤ ρ⁻¹ * L.n * r :=
    le_trans (le_of_eq (by field_simp))
      (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right le (by positivity)).trans enough) (by positivity))
  refine ⟨fun enough => ?_, fun enough => ?_, fun enough => ?_⟩
  · exact L.secret_close (by omega) range worth (by linarith [bits ((one_mul ρ).trans_le counts.1) enough s_pos])
  · exact L.public_statistically_close (by omega) range worth (by linarith [bits counts.2.1 enough (by positivity)])
  · exact (L.public_close (by omega) range worth (by linarith [bits counts.2.2 enough s_pos])).mono le_rfl
      fun M close => ⟨close, (separation_of_pointwise close).resistsQueries (isRandomPerm_law (L.encrypt_bijective M))
        (L.card_block ▸ Nat.le_of_add_right_le range.add_two_le)⟩

theorem lowMC_large_block : LowMCLargeBlock := by
  refine ⟨fun δ pos => ?_, ?_, ?_⟩
  · exact roundsPerInput_of_worth 3 2 (2 + δ / 3) two_pos (by norm_num) (by norm_num) (by linarith)
      ((inv_strictAnti₀ two_pos (by linarith)).trans_eq (by norm_num)) ⟨by linarith, by linarith, by linarith⟩
  · apply roundsPerInput_of_worth 31 26 (7.55 / 3) <;> norm_num
  · apply roundsPerInput_of_worth 139 205 (8.85 / 2) <;> norm_num

theorem lowMC_sbox_qualifies : LowMCSBoxQualifies := by
  unfold LowMCSBoxQualifies
  decide +kernel

theorem lowMC_129_bits : LowMC129Bits := by
  intro L t r sbox boxes full range enough
  have bits : L.n = 129 := by rw [LowMC.n, boxes, full]
  refine L.public_close (by omega) (bits ▸ range) (L.τ_le_of_129_bits full (sbox ▸ lowMC_sbox_qualifies.2) boxes) ?_
  rw [bits, Nat.cast_ofNat]
  linarith [Nat.cast_nonneg (α := ℝ) t]

theorem lowMC_partial_layers : LowMCPartialLayers := by
  refine ⟨315, fun L t r s hn range enough => ?_⟩
  have worth := L.τ_le_of_any_layer hn
  rw [div_le_iff₀ (Nat.cast_pos.2 L.g_pos)] at enough
  have bits : 3 * (L.n * t + s) ≤ L.g / 105 * r := by linarith
  exact ⟨L.secret_close hn range worth (by linarith [range.pos, (by positivity : (0 : ℝ) ≤ L.n * t)]),
    L.public_close hn range worth (by linarith [Nat.cast_nonneg (α := ℝ) L.n]),
    fun _ => L.schedule_close hn range worth bits⟩

end OptimalRounds
