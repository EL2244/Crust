import WeightedVote.Vote.Hybrids
import WeightedVote.Examples
import WeightedVote.Levels

/-!
# The vote is as secure as LPN is hard

Theorem 3.3 loses only a polynomial factor, apart from its statistical error `2 ^ (-L)`. The choice `L = N` gives the
security claimed in Theorem 3.5, and `L = lg² N` gives that of Corollary 3.6.
-/

namespace WeightedVote
open Complexity Cryptography Filter Shared

/-- Any polynomial parameters that satisfy condition (3.1) give a weak PRF, at every level of security at which LPN is hard
and the statistical error is small. -/
theorem isWeakPRF_vote_of_parameters {level : Level} [level.IsStandard] {η : ℕ → ℝ} {L R T : ℕ → ℕ} (hR : PolyBounded R)
    (hT : PolyBounded T) (large : ∀ᶠ N in atTop, LargeLevels (η N) (L N) (T N)) (deep : ∀ N, 2 ^ L N * T N ≤ 2 ^ R N)
    (error : level fun N _ ε => 1 / 2 ^ L N ≤ ε) (hard : DecisionLPN level η) :
    IsWeakPRF level fun N => vote N (R N) (T N) := by
  refine isWeakPRF_iff.2 <| Level.of_reduces (Level.and hard error (by monotonic) (by monotonic)) <|
    .intro_poly (t := fun N => 168 * R N * T N * (N + R N) + 1 + 2 * (R N * T N)) (by monotonic) (by monotonic)
      (by fun_prop) 3 ?_
  filter_upwards [large] with N large S _ big ⟨hard, error⟩ q hq
  have pos : 0 < S := by omega
  have size : S + q * (168 * R N * T N * (N + R N)) ≤ S ^ 3 := calc
    _ ≤ S + S * (168 * R N * T N * (N + R N)) := by gcongr
    _ = S * (168 * R N * T N * (N + R N) + 1) * 1 := by ring
    _ ≤ S * S * S := Nat.mul_le_mul (Nat.mul_le_mul_left S (by omega)) pos
    _ = _ := by ring
  refine (pseudorandom_vote large (deep N) ((hard q (by omega)).mono size le_rfl)).mono le_rfl ?_
  have one : (1 : ℝ) ≤ S := mod_cast pos
  have samples : (q : ℝ) ≤ S := mod_cast hq
  have voters : 2 * (R N * T N : ℝ) ≤ S := by exact_mod_cast (by omega : 2 * (R N * T N) ≤ S)
  calc _ = R N * T N * (1 / (S : ℝ) ^ 3 + q * (1 / 2 ^ L N)) := by ring
    _ ≤ S / 2 * (S / (S : ℝ) ^ 3 + S * (1 / (S : ℝ) ^ 3)) := by gcongr ?_ * (?_ / _ + ?_ * ?_); linarith
    _ = 1 / S := by field_simp; ring

/-- The security claimed in **Theorem 3.5**. -/
theorem isWeakPRF_vote {L : Level} [L.IsStandard] {d : ℕ} {η : ℕ → ℝ} (rate : BelowHalf d η) (hard : DecisionLPN L η) :
    IsWeakPRF L fun N => vote N (levels d N) (levelSize d N) := by
  refine isWeakPRF_vote_of_parameters (L := fun N => N) (by unfold levels levelSize; fun_prop)
    (by unfold levelSize; fun_prop) ?_ (fun N => ?_) (Level.of_le_inv_two_pow (.of_forall fun _ => le_rfl)) hard
  · filter_upwards [rate, eventually_ge_atTop 1] with N ⟨nonneg, le⟩ one
    have pos : (0 : ℝ) < N ^ d := by positivity
    have gap : (0 : ℝ) < 1 / N ^ d := by positivity
    refine ⟨nonneg, by linarith, one, ⟨(N + 3) * N ^ (2 * d), by rw [levelSize]; ring⟩, ?_⟩
    calc _ ≤ 8 * (N + 3) / (2 * (1 / (N : ℝ) ^ d)) ^ 2 := by gcongr; linarith
      _ = levelSize d N - 1 := by rw [levelSize]; push_cast; field_simp; ring
      _ ≤ _ := by linarith
  · rw [levels, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog one_lt_two _)

/-- The size of a level in Corollary 3.6. The constant `c` depends on the noise rate. -/
def fewLevelSize (c N : ℕ) : ℕ := 2 * c * ((N.log2 + 1) ^ 2 + 3) + 1

/-- The number of levels in Corollary 3.6. -/
def fewLevels (c N : ℕ) : ℕ := (N.log2 + 1) ^ 2 + fewLevelSize c N

/-- That makes `O(lg⁴ N)` voters. -/
theorem few_voters_le (c : ℕ) {N : ℕ} (two : 2 ≤ N) :
    fewLevels c N * fewLevelSize c N ≤ (14 * c + 5) * (14 * c + 1) * N.log2 ^ 4 := by
  have one : 1 ≤ N.log2 := (Nat.le_log2 (by omega)).2 two
  have square : (N.log2 + 1) ^ 2 ≤ 4 * N.log2 ^ 2 := by nlinarith
  have pos : 1 ≤ N.log2 ^ 2 := Nat.pow_pos one
  have size : fewLevelSize c N ≤ 2 * c * (7 * N.log2 ^ 2) + N.log2 ^ 2 :=
    Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) pos
  exact (Nat.mul_le_mul (Nat.add_le_add square size) size).trans_eq (by ring)

/-- The security claimed in **Corollary 3.6**. -/
theorem isWeakPRF_fewVoters {η : ℝ} (nonneg : 0 ≤ η) (half : η < 1 / 2) : ∃ c, DecisionLPN Polynomially (fun _ => η) →
    IsWeakPRF Polynomially fun N => vote N (fewLevels c N) (fewLevelSize c N) := by
  obtain ⟨c, hc⟩ := exists_nat_ge (4 / (1 - 2 * η) ^ 2)
  refine ⟨c, isWeakPRF_vote_of_parameters (L := fun N => (N.log2 + 1) ^ 2) (by unfold fewLevels fewLevelSize; fun_prop)
    (by unfold fewLevelSize; fun_prop) (.of_forall fun N => ?large) (fun N => ?deep) fun e => ?negligible⟩
  case large =>
    have one : 1 ≤ (N.log2 + 1) ^ 2 := Nat.pow_pos N.log2.succ_pos
    rw [fewLevelSize]
    generalize (N.log2 + 1) ^ 2 = L at one ⊢
    refine ⟨nonneg, half, one, ⟨c * (L + 3), by ring⟩, ?_⟩
    push_cast
    calc _ = 2 * (4 / (1 - 2 * η) ^ 2) * (L + 3) + 0 := by ring
      _ ≤ _ := by gcongr; norm_num
  case deep =>
    rw [fewLevels, pow_add 2 ((N.log2 + 1) ^ 2)]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  case negligible =>
    filter_upwards [eventually_ge_atTop (2 ^ e), eventually_gt_atTop 0] with N hN pos
    have log : e ≤ N.log2 + 1 := ((Nat.le_log2 pos.ne').2 hN).trans (Nat.le_succ _)
    have le : N ^ e ≤ 2 ^ (N.log2 + 1) ^ 2 :=
      (pow_le_two_pow_log2 N e).trans (Nat.pow_le_pow_right two_pos (by rw [pow_two]; exact Nat.mul_le_mul_left _ log))
    simpa using one_div_natCast_le (Nat.pow_pos pos) le

end WeightedVote
