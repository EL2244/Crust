import Proof.Sharp.FourthRoot
import Proof.Sharp.Retry
import Proof.Decimal
import Proof.Game.Sampler

/-! # The fourth-root map on P-384 and P-521: preimages, success rate and the retry loop -/
namespace HashToGroup.Proof
open NistP Finset Game
open scoped Classical

variable {C : Curve}

namespace ConstsFourth
variable (k : ConstsFourth C)

private theorem sqrt_facts : 0 < √(C.p : ℝ) ∧ √(C.p : ℝ) * √(C.p : ℝ) = C.p :=
  ⟨Real.sqrt_pos.2 (by exact_mod_cast C.p_prime.pos), Real.mul_self_sqrt (Nat.cast_nonneg _)⟩

/-- One try of the inverse succeeds with probability 1/2 ± (260 / √p + 64 / p), at every point. -/
theorem abs_success_sub_le (P : C.Point) :
    |(#{c | (k.sampleFourth P c).isSome} : ℝ) / (2 * C.p) - 1 / 2| ≤ 260 / √(C.p : ℝ) + 64 / C.p := by
  obtain ⟨s0, s1⟩ := sqrt_facts (C := C)
  have hp : (0 : ℝ) < C.p := s1 ▸ mul_pos s0 s0
  have e : (#{c | (k.sampleFourth P c).isSome} : ℝ) / (2 * C.p) - 1 / 2
      = (#{c | (k.sampleFourth P c).isSome} - C.p) / (2 * C.p) := by field_simp
  rw [e, abs_div, abs_of_pos (a := 2 * (C.p : ℝ)) (by positivity), div_le_iff₀ (by positivity)]
  refine (k.sampleFourth_success P).trans ?_
  have : (260 / √(C.p : ℝ) + 64 / C.p) * (2 * C.p) = 520 * √(C.p : ℝ) + 128 := by
    field_simp; linear_combination -520 * s1
  linarith

/-- Every point has probability (1 ± (522 / √p + 2500 / p)) / n. -/
theorem abs_relative_mapFourth_le (P : C.Point) :
    |(fibre k.mapFourth P : ℝ) / C.p ^ 2 * C.n - 1| ≤ 522 / √(C.p : ℝ) + 2500 / C.p := by
  obtain ⟨s0, s1⟩ := sqrt_facts (C := C)
  have hp : (0 : ℝ) < C.p := s1 ▸ mul_pos s0 s0
  have s2 : 1 ≤ √(C.p : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast C.p_prime.one_le)
  have s3 : 2 ≤ √(C.p : ℝ) := Real.le_sqrt_of_sq_le (by
    have : 2 ^ 2 ≤ C.p := C.three_lt_p
    exact_mod_cast this)
  have h1 := k.abs_fibre_mapFourth_sub_le P
  have h2 : |(C.n : ℝ) - C.p| ≤ 2 * √(C.p : ℝ) + 1 := by
    have := abs_le.1 (abs_trace_le C)
    simp only [trace] at this
    push_cast at this
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have e : (fibre k.mapFourth P : ℝ) / C.p ^ 2 * C.n - 1
      = ((fibre k.mapFourth P - C.p) * (C.n - C.p) + C.p * ((fibre k.mapFourth P - C.p) + (C.n - C.p))) / C.p ^ 2 := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos (a := (C.p : ℝ) ^ 2) (by positivity), div_le_iff₀ (by positivity)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hp]
  have h3 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2)) hp.le
  have : (522 / √(C.p : ℝ) + 2500 / C.p) * C.p ^ 2 = C.p * (522 * √(C.p : ℝ) + 2500) := by
    field_simp; linear_combination -522 * s1
  nlinarith

private theorem le_pow (a c M e : ℕ) (h : 0 < M ∧ M ^ 2 ≤ C.p ∧ (a * C.p + c * M) * 2 ^ e ≤ M * C.p) :
    (a : ℝ) / √(C.p : ℝ) + c / C.p ≤ 1 / 2 ^ e := by
  have hp : (0 : ℝ) < C.p := by exact_mod_cast C.p_prime.pos
  have h0 : (0 : ℝ) < M := by exact_mod_cast h.1
  have h1 : (M : ℝ) ≤ √(C.p : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast h.2.1)
  have h2 : ((a : ℝ) * C.p + c * M) * 2 ^ e ≤ M * C.p := by exact_mod_cast h.2.2
  refine le_trans (by gcongr : _ ≤ (a : ℝ) / M + c / C.p) ?_
  rw [div_add_div _ _ h0.ne' hp.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private theorem rate (h : (260 : ℕ) / √(C.p : ℝ) + (64 : ℕ) / C.p ≤ 1 / 2 ^ 16) (P : C.Point) :
    (1 / 2 - 1 / 2 ^ 16 : ℝ) * (2 * C.p) ≤ #{c | (k.sampleFourth P c).isSome} := by
  have hp : (0 : ℝ) < C.p := by exact_mod_cast C.p_prime.pos
  push_cast at h
  rw [← le_div_iff₀ (by positivity)]
  linarith [(abs_le.1 (k.abs_success_sub_le P)).1]

end ConstsFourth

theorem successR_384 (P : P384.Point) :
    |(#{c | (k384.sampleFourth P c).isSome} : ℝ) / (2 * P384.p) - 1 / 2| ≤ 1 / 2 ^ 183 :=
  (k384.abs_success_sub_le P).trans (ConstsFourth.le_pow 260 64 (2 ^ 192 - 2 ^ 70) 183 (by decide +kernel))

theorem successR_521 (P : P521.Point) :
    |(#{c | (k521.sampleFourth P c).isSome} : ℝ) / (2 * P521.p) - 1 / 2| ≤ 1 / 2 ^ 252 :=
  (k521.abs_success_sub_le P).trans (ConstsFourth.le_pow 260 64 (141 * 2 ^ 260 / 100) 252 (by decide +kernel))

theorem pointwiseR_384 (P : P384.Point) :
    |(fibre k384.mapFourth P : ℝ) / P384.p ^ 2 * P384.n - 1| ≤ 1 / 2 ^ 182 :=
  (k384.abs_relative_mapFourth_le P).trans
    (ConstsFourth.le_pow 522 2500 (2 ^ 192 - 2 ^ 70) 182 (by decide +kernel))

theorem pointwiseR_521 (P : P521.Point) :
    |(fibre k521.mapFourth P : ℝ) / P521.p ^ 2 * P521.n - 1| ≤ 1 / 2 ^ 251 :=
  (k521.abs_relative_mapFourth_le P).trans
    (ConstsFourth.le_pow 522 2500 (141 * 2 ^ 260 / 100) 251 (by decide +kernel))

private theorem total_384 : tv k384.mapFourth + 2 * (((2 : ℝ) ^ P384.bits - P384.p) / 2 ^ P384.bits)
    + (1 / P384.p + (1 - (1 / 2 - 1 / 2 ^ 16)) ^ 256) ≤ 2 ^ (-191.499 : ℝ) := by
  have := k384.tv_mapFourth_add_le (1 / P384.p + (1 - (1 / 2 - 1 / 2 ^ 16)) ^ 256) (2 ^ 192 - 1) 14145
    (10 ^ 4 * 2 ^ 192) (by decide +kernel) (by decide +kernel)
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat,
    Rat.cast_natCast] at this
  exact this.trans (div_le_rpow (m := 191499) (by norm_num) (by decide +kernel))

private theorem rate_384 (P : P384.Point) :
    (1 / 2 - 1 / 2 ^ 16 : ℝ) * (2 * P384.p) ≤ #{c | (k384.sampleFourth P c).isSome} :=
  k384.rate (ConstsFourth.le_pow 260 64 (2 ^ 100) 16 (by decide +kernel)) P

/-- P-384: 256 tries turn a uniform point into bytes within 2^-191.499 of uniform, failure counted. -/
theorem simulatorR_384 : (1 / 2) * (∑ b, |retryLaw k384.sampleFourth 256 b - 1 / Fintype.card (Bytes P384 × Bytes P384)|
    + ∑ P, retryProb (k384.sampleFourth P) 256 none / Fintype.card P384.Point) ≤ 2 ^ (-191.499 : ℝ) :=
  (k384.simulatorR_le_of_rate rate_384 _).trans total_384

theorem jointDistFourth_384 : jointDist (deriveFourth k384) (toBytes k384.sampleFourth 256) ≤ 2 ^ (-191.499 : ℝ) :=
  (k384.jointDistFourth_le_of_rate rate_384 _).trans total_384

private theorem total_521 : tv k521.mapFourth + 2 * (((2 : ℝ) ^ P521.bits - P521.p) / 2 ^ P521.bits)
    + (1 / P521.p + (1 - (1 / 2 - 1 / 2 ^ 16)) ^ 320) ≤ 2 ^ (-259.999 : ℝ) := by
  have := k521.tv_mapFourth_add_le (1 / P521.p + (1 - (1 / 2 - 1 / 2 ^ 16)) ^ 320) (141421 * 2 ^ 260 / 10 ^ 5) 10005
    (10 ^ 4 * 2 ^ 260) (by decide +kernel) (by decide +kernel)
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat,
    Rat.cast_natCast] at this
  exact this.trans (div_le_rpow (m := 259999) (by norm_num) (by decide +kernel))

private theorem rate_521 (P : P521.Point) :
    (1 / 2 - 1 / 2 ^ 16 : ℝ) * (2 * P521.p) ≤ #{c | (k521.sampleFourth P c).isSome} :=
  k521.rate (ConstsFourth.le_pow 260 64 (2 ^ 100) 16 (by decide +kernel)) P

/-- P-521: 320 tries turn a uniform point into bytes within 2^-259.999 of uniform, failure counted. -/
theorem simulatorR_521 : (1 / 2) * (∑ b, |retryLaw k521.sampleFourth 320 b - 1 / Fintype.card (Bytes P521 × Bytes P521)|
    + ∑ P, retryProb (k521.sampleFourth P) 320 none / Fintype.card P521.Point) ≤ 2 ^ (-259.999 : ℝ) :=
  (k521.simulatorR_le_of_rate rate_521 _).trans total_521

theorem jointDistFourth_521 : jointDist (deriveFourth k521) (toBytes k521.sampleFourth 320) ≤ 2 ^ (-259.999 : ℝ) :=
  (k521.jointDistFourth_le_of_rate rate_521 _).trans total_521

end HashToGroup.Proof
