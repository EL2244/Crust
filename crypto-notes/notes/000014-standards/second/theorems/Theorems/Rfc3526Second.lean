import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.LucasPrimality
import Standards.Rfc3526Second
import Theorems.Field

/-! # RFC 3526, second text: the formulas with the real number π, and the orders in the groups -/
namespace Standards.Rfc3526Second
open Finset Real

/-! ## The digits of π -/

/-- Term `j` of the series, counted from term `n`. -/
def term (x u n j : ℕ) : ℤ := (-1) ^ j * (u / (x * x) ^ j / (2 * (n + j) + 1) : ℕ)

theorem arctanSeries_eq (x : ℕ) (h : 2 ≤ x) (N u n : ℕ) (hu : u < (x * x) ^ N) :
    arctanSeries x u n h = ∑ j ∈ range N, term x u n j := by
  induction N generalizing u n with
  | zero => obtain rfl : u = 0 := by simpa using hu
            simp [arctanSeries]
  | succ N ih =>
    rw [arctanSeries]
    split
    · simp [*, term]
    · rw [ih _ _ (Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])), sum_range_succ', sub_eq_neg_add, ← sum_neg_distrib]
      congr 1
      · refine sum_congr rfl fun j _ => ?_
        simp only [term, Nat.div_div_eq_div_mul, pow_succ', add_assoc, add_comm 1 j]; ring
      · simp [term]

/-- Each term is off by less than 1, and so is what follows the last. -/
theorem abs_arctan_sub_le (x : ℕ) (h : 2 ≤ x) (s N : ℕ) (hs : s ≤ (x * x) ^ N) :
    |s * arctan (x : ℝ)⁻¹ - (∑ j ∈ range N, term x (s / x) 0 j : ℤ)| ≤ N + 1 := by
  have hx : (2 : ℝ) ≤ x := by exact_mod_cast h
  let d (j : ℕ) : ℕ := x * (x * x) ^ j * (2 * j + 1)
  have dpos (j) : 0 < d j := by positivity
  let f (j : ℕ) : ℝ := s / d j
  have sum : HasSum (fun j => (-1) ^ j * f j) (s * arctan (x : ℝ)⁻¹) := by
    convert (hasSum_arctan (x := (x : ℝ)⁻¹) (by rw [norm_inv, norm_natCast]; exact inv_lt_one_of_one_lt₀ (by linarith))).mul_left (s : ℝ) using 2 with j
    simp only [f, d, inv_pow]; push_cast; field_simp; ring
  have anti : Antitone f := fun i j hij => div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast dpos i)
    (by exact_mod_cast (by simp only [d]; gcongr : d i ≤ d j))
  have tail := alternating_series_error_bound f anti
    (by simpa [abs_mul, f, abs_div] using sum.summable.abs) N
  have last : f N ≤ 1 := by
    rw [div_le_one (by exact_mod_cast dpos N)]
    exact_mod_cast hs.trans (by simp only [d]; nlinarith [Nat.zero_le ((x * x) ^ N), Nat.zero_le (x * (x * x) ^ N * N)])
  have each (j) : |(-1) ^ j * f j - term x (s / x) 0 j| ≤ 1 := by
    have : (term x (s / x) 0 j : ℝ) = (-1) ^ j * ⌊f j⌋₊ := by
      simp only [term, f, d, Nat.div_div_eq_div_mul, Nat.floor_div_eq_div, zero_add, mul_assoc]; push_cast; rfl
    rw [this, ← mul_sub, abs_mul, abs_neg_one_pow, one_mul]
    exact Nat.abs_sub_floor_le (by positivity)
  rw [sum.tsum_eq] at tail
  calc _ ≤ _ + |∑ j ∈ range N, (-1) ^ j * f j - (∑ j ∈ range N, term x (s / x) 0 j : ℤ)| := abs_sub_le ..
    _ ≤ 1 + N := add_le_add (tail.trans last) <| by
      rw [Int.cast_sum, ← sum_sub_distrib]
      exact (abs_sum_le_sum_abs ..).trans (by simpa using sum_le_card_nsmul (range N) _ 1 fun j _ => each j)
    _ = _ := add_comm ..

/-- The sum of `f a, …, f (a + 2^d - 1)` by halves, which a kernel evaluates without deep recursion. -/
def halves (f : ℕ → ℤ) (a : ℕ) : ℕ → ℤ
  | 0 => f a
  | d + 1 => halves f a d + halves f (a + 2 ^ d) d

theorem halves_eq (f : ℕ → ℤ) (a d : ℕ) : halves f a d = ∑ j ∈ range (2 ^ d), f (a + j) := by
  induction d generalizing a with
  | zero => simp [halves]
  | succ d ih => simp [halves, ih, pow_succ, mul_two, sum_range_add, add_assoc]

/-- `piTimes` from `2^d` terms of each series. -/
def piSum (d s : ℕ) : ℤ := 8 * halves (term 3 (s / 3) 0) 0 d + 4 * halves (term 7 (s / 7) 0) 0 d

theorem piTimes_eq {d s : ℕ} (hs : s ≤ (3 * 3) ^ 2 ^ d) : piTimes s = piSum d s := by
  have (x) (h : 3 ≤ x) : s / x < (x * x) ^ 2 ^ d :=
    Nat.div_lt_of_lt_mul (hs.trans_lt ((Nat.pow_le_pow_left (Nat.mul_le_mul h h) _).trans_lt
      ((Nat.lt_mul_iff_one_lt_left (by positivity)).2 (by omega))))
  simp only [piTimes, piSum, halves_eq, zero_add, arctanSeries_eq _ _ _ _ _ (this _ le_rfl),
    arctanSeries_eq _ _ _ _ _ (this 7 (by omega))]

theorem abs_pi_sub_le {d s : ℕ} (hs : s ≤ (3 * 3) ^ 2 ^ d) : |s * π - piSum d s| ≤ 12 * (2 ^ d + 1) := by
  have a := abs_arctan_sub_le 3 (by omega) s _ hs
  have b := abs_arctan_sub_le 7 (by omega) s _ (hs.trans (Nat.pow_le_pow_left (by omega) _))
  have c : s * π = 8 * (s * arctan 3⁻¹) + 4 * (s * arctan 7⁻¹) := by
    linear_combination -4 * s * two_mul_arctan_inv_3_add_arctan_inv_7
  simp only [piSum, halves_eq, zero_add, abs_le, c] at *
  push_cast at *
  constructor <;> linarith

/-! ## What a kernel checks of a number of this form -/

/-- The 64 further bits decide the integer part unless they are close to all zeros or all ones. -/
theorem floor_eq {y : ℝ} {A : ℤ} (h : |y * 2 ^ 64 - A| ≤ 2 ^ 16) (hA : (A - 2 ^ 16) / 2 ^ 64 = (A + 2 ^ 16) / 2 ^ 64) :
    ⌊y⌋ = A / 2 ^ 64 := by
  have lo : (A / 2 ^ 64 * 2 ^ 64 + 2 ^ 16 : ℤ) ≤ A := by omega
  have hi : A + 2 ^ 16 < (A / 2 ^ 64 + 1) * 2 ^ 64 := by omega
  rw [← Int.cast_le (R := ℝ)] at lo; rw [← Int.cast_lt (R := ℝ)] at hi
  rw [abs_le] at h; push_cast at lo hi
  rw [Int.floor_eq_iff]
  constructor <;> linarith

/-- `f y`, in a form that makes a kernel evaluate `y` first. -/
def force (y : ℕ) (f : ℕ → ℕ) : ℕ :=
  match y with
  | 0 => f 0
  | n + 1 => f (n + 1)

theorem force_eq (y : ℕ) (f : ℕ → ℕ) : force y f = f y := by cases y <;> rfl

/-- Square and multiply by 2 along the low `2^d` bits of `e`, by halves. -/
def ladder (p e : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x * x * 2 ^ (e % 2) % p
  | d + 1, x => force (ladder p (e / 2 ^ 2 ^ d) d x) (ladder p e d)

theorem ladder_eq (p e d x : ℕ) : ladder p e d x = x ^ 2 ^ 2 ^ d * 2 ^ (e % 2 ^ 2 ^ d) % p := by
  induction d generalizing e x with
  | zero => simp [ladder, pow_two]
  | succ d ih =>
    rw [ladder, force_eq, ih, ih, Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, pow_succ 2 d, pow_mul, pow_two, Nat.mod_mul]
    congr 1; ring

theorem ladder_one {p e d : ℕ} (h : e < 2 ^ 2 ^ d) : ladder p e d 1 = 2 ^ e % p := by
  rw [ladder_eq, one_pow, one_mul, Nat.mod_eq_of_lt h]

/-- `A` approximates `2^(k + 64) c` and decides `[2^k c]`, which with `X` fills the middle bits, and `2^q = 1`
modulo `2q + 1`. -/
def Checks (k X : ℕ) (A : ℤ) : Prop :=
  k ≤ 8062 ∧ (A - 2 ^ 16) / 2 ^ 64 = (A + 2 ^ 16) / 2 ^ 64 ∧ 0 < A / 2 ^ 64 ∧ A / 2 ^ 64 + X < 2 ^ (k + 2) ∧
    force (2 ^ (k + 129) - 2 ^ (k + 65) - 1 + 2 ^ 63 * (A / 2 ^ 64 + X)).toNat (fun q => ladder (2 * q + 1) q 13 1) = 1

instance (k X : ℕ) (A : ℤ) : Decidable (Checks k X A) := inferInstanceAs (Decidable (_ ∧ _))

/-- The high and the low 64 bits are ones, and 2 has an order that divides `(p - 1) / 2`. -/
theorem Checks.shape {k X p : ℕ} {A : ℤ} (h : Checks k X A)
    (e : (p : ℤ) = 2 ^ (k + 130) - 2 ^ (k + 66) - 1 + 2 ^ 64 * (A / 2 ^ 64 + X)) :
    (2 ^ (k + 130) ≤ p + 2 ^ (k + 66) ∧ p < 2 ^ (k + 130) ∧ 2 ^ 64 ∣ p + 1) ∧ 2 ^ (p / 2) % p = 1 := by
  obtain ⟨hk, -, h0, h1, h⟩ := h
  rw [force_eq] at h
  generalize hq : Int.toNat _ = q at h
  have lt (h : q < 2 ^ (k + 130)) : q < 2 ^ 2 ^ 13 := h.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have : ((2 ^ k : ℕ) : ℤ) = 2 ^ k := by push_cast; rfl
  have : 0 < 2 ^ k := by positivity
  rw [ladder_one (lt (by simp only [pow_add] at *; omega))] at h
  simp only [pow_add] at e h1 hq ⊢
  rw [← show p = 2 * q + 1 by omega] at h
  rw [show p / 2 = q by omega]
  omega

/-- `p` is prime, and `g` has the order `(p - 1) / 2` modulo `p`. -/
def Generates (g p : ℕ) : Prop := p.Prime ∧ orderOf (g : ZMod p) = p / 2

/-- If `q` is prime and `2^q = 1` modulo `p = 2q + 1`, then -2 has the order `p - 1`, and so `p` is prime. -/
theorem prime_of_half {p : ℕ} (hq : (p / 2).Prime) (h64 : 2 ^ 64 ∣ p + 1) (h : 2 ^ (p / 2) % p = 1) :
    Generates 2 p := by
  rw [Generates, Nat.cast_two]
  obtain ⟨e, h7⟩ : p = 2 * (p / 2) + 1 ∧ 7 ≤ p := by omega
  generalize p / 2 = q at *
  have ne (a : ℕ) (ha : 0 < a) (h : a < 7) : (a : ZMod p) ≠ 0 := fun z =>
    absurd (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff ..).1 z)) (by omega)
  have two : (2 : ZMod p) ^ q = 1 := by simpa using congrArg (Nat.cast (R := ZMod p)) h
  have odd : (-2 : ZMod p) ^ q = -1 := by rw [(hq.odd_of_ne_two (by omega)).neg_pow, two]
  have := Fact.mk hq
  refine ⟨lucas_primality p (-2) ?_ fun r hr hd => ?_, orderOf_eq_prime two fun z => ne 1 (by omega) (by omega) ?_⟩
  · rw [show p - 1 = 2 * q by omega, pow_mul', odd]; simp
  · rw [show p - 1 = 2 * q by omega] at *
    rcases (Nat.Prime.dvd_mul hr).1 hd with hd | hd
    · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 hd, Nat.mul_div_cancel_left _ two_pos, odd]
      exact fun z => ne 2 (by omega) (by omega) (by push_cast; linear_combination -z)
    · rw [(Nat.prime_dvd_prime_iff_eq hr hq).1 hd, Nat.mul_div_cancel _ hq.pos]
      exact fun z => ne 3 (by omega) (by omega) (by push_cast; linear_combination z)
  · push_cast; linear_combination z

/-! ## The groups -/

theorem checks : ∀ G ∈ groups, Checks G.k G.offset (piSum 12 (2 ^ (G.k + 64))) := by decide +kernel

variable {G : Group} (hG : G ∈ groups)
include hG

theorem enough : 2 ^ (G.k + 64) ≤ (3 * 3) ^ 2 ^ 12 := by
  have : G.k + 64 ≤ 2 * 2 ^ 12 := by have := (checks G hG).1; omega
  generalize 2 ^ 12 = N at *
  exact (Nat.pow_le_pow_right (by omega) this).trans ((pow_mul 2 2 N).le.trans (Nat.pow_le_pow_left (by omega) N))

theorem floorPi_eq : floorPi G.k = ⌊(2 : ℝ) ^ G.k * π⌋ := by
  rw [floorPi, piTimes_eq (enough hG), floor_eq _ (checks G hG).2.1]
  have := (abs_pi_sub_le (enough hG)).trans (b := 12 * (2 ^ 12 + 1)) (c := 2 ^ 16) (by norm_num)
  rwa [Nat.cast_pow, Nat.cast_two, pow_add, mul_right_comm] at this

/-- 2 to 7: the primes. -/
theorem prime_eq : (G.prime : ℤ) = 2 ^ G.b - 2 ^ (G.b - 64) - 1 + 2 ^ 64 * (⌊(2 : ℝ) ^ (G.b - 130) * π⌋ + G.offset) := by
  rw [Group.prime, floorPi_eq hG, Group.b, Nat.add_sub_cancel, show G.k + 130 - 64 = G.k + 66 by omega]
  have : (2 : ℤ) ^ (G.k + 66) < 2 ^ (G.k + 130) := by gcongr <;> omega
  exact Int.natAbs_of_nonneg (add_nonneg (by omega)
    (mul_nonneg (by norm_num) (add_nonneg (Int.floor_nonneg.2 (by positivity)) (Int.natCast_nonneg _))))

theorem shape : (2 ^ G.b ≤ G.prime + 2 ^ (G.b - 64) ∧ G.prime < 2 ^ G.b ∧ 2 ^ 64 ∣ G.prime + 1) ∧
    2 ^ (G.prime / 2) % G.prime = 1 :=
  (checks G hG).shape <| by rw [prime_eq hG, ← piTimes_eq (enough hG), ← floorPi, floorPi_eq hG, Group.b, Nat.add_sub_cancel]; rfl

/-- The numbers are prime if their halves are, and then the generator has the order `(p - 1) / 2`. -/
theorem prime_of_prime_half (hq : (G.prime / 2).Prime) : Generates generator G.prime :=
  prime_of_half hq (shape hG).1.2.2 (shape hG).2

omit hG in
/-- 9. -/
theorem ids : groups.map (fun G => (G.id, G.b)) = [(5, 1536), (14, 2048), (15, 3072), (16, 4096), (17, 6144), (18, 8192)] :=
  rfl

end Standards.Rfc3526Second
