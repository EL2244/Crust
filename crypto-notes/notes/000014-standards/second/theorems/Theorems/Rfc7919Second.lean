import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Size
import Mathlib.FieldTheory.Finite.Basic
import Standards.Rfc7919Second
import Theorems.Rfc3526Second

/-! # RFC 7919, second text: the formulas with the real number e, the orders in the groups, and the examples -/
namespace Standards.Rfc7919Second
open Finset Real Nat Rfc3526Second
set_option exponentiation.threshold 1023

/-! ## The digits of e -/

theorem factorialSeries_eq (N t n : ℕ) (ht : t < 2 ^ N) :
    factorialSeries t n = ∑ j ∈ range N, t / (n + 2).ascFactorial j := by
  induction N generalizing t n with
  | zero => obtain rfl : t = 0 := by simpa using ht
            simp [factorialSeries]
  | succ N ih =>
    rw [factorialSeries]
    split
    · simp [*]
    · rw [ih _ _ (Nat.div_lt_of_lt_mul (ht.trans_le (by rw [pow_succ']; gcongr; omega))), sum_range_succ', add_comm]
      simp only [Nat.div_div_eq_div_mul, ascFactorial_succ, succ_ascFactorial, ascFactorial_zero, Nat.div_one]

theorem eTimes_eq {N s : ℕ} (hs : s < 2 ^ N) : eTimes s = ∑ j ∈ range (N + 1), s / j ! := by
  rw [eTimes, factorialSeries_eq N _ _ hs, sum_range_succ', add_comm]
  have (j : ℕ) : (0 + 2).ascFactorial j = (j + 1)! := by simpa [add_comm] using factorial_mul_ascFactorial 1 j
  simp [this]

/-- Each term is off by less than 1, and what follows the last by at most 4. -/
theorem abs_e_sub_le {N s : ℕ} (hs : s < 2 ^ N) : |s * rexp 1 - eTimes s| ≤ N + 5 := by
  have tail := Real.exp_bound (x := 1) (by simp) (n := N + 1) (by omega)
  have big : (2 : ℝ) ^ N ≤ (N + 1)! := by exact_mod_cast (by simpa [add_comm] using factorial_mul_pow_le_factorial (m := 1) (n := N))
  have hs' : (s : ℝ) ≤ 2 ^ N := by exact_mod_cast hs.le
  have each (j : ℕ) : |(s : ℝ) * (1 ^ j / j !) - (s / j ! : ℕ)| ≤ 1 := by
    rw [one_pow, mul_one_div, ← Nat.floor_div_eq_div (K := ℝ)]
    exact Nat.abs_sub_floor_le (by positivity)
  rw [eTimes_eq hs]
  calc _ ≤ _ + |s * ∑ j ∈ range (N + 1), (1 : ℝ) ^ j / (j !) - (∑ j ∈ range (N + 1), s / j ! : ℕ)| := abs_sub_le ..
    _ ≤ 4 + (N + 1) := add_le_add ?_ ?_
    _ = _ := by ring
  · rw [← mul_sub, abs_mul, abs_cast]
    refine (mul_le_mul (hs'.trans big) tail (abs_nonneg _) (by positivity)).trans ?_
    simp; field_simp; linarith [cast_nonneg (α := ℝ) N]
  · rw [cast_sum, mul_sum, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans (by simpa using sum_le_card_nsmul (range (N + 1)) _ 1 fun j _ => each j)

/-! ## The groups -/

theorem checks : ∀ G ∈ groups, Checks G.k G.X (eTimes (2 ^ (G.k + 64))) := by decide +kernel

section
variable {G : Group} (hG : G ∈ groups)
include hG

theorem floorE_eq : (floorE G.k : ℤ) = ⌊(2 : ℝ) ^ G.k * rexp 1⌋ := by
  have hk : (G.k : ℝ) ≤ 8062 := by exact_mod_cast (checks G hG).1
  have := abs_e_sub_le (Nat.pow_lt_pow_right one_lt_two (lt_add_one (G.k + 64)))
  rw [floor_eq _ (checks G hG).2.1, floorE, Int.natCast_div, cast_pow, cast_two]
  rw [cast_pow, cast_two, pow_add, mul_right_comm] at this
  exact this.trans (by push_cast; linarith)

omit hG in
theorem modulus_eq (k X : ℕ) : (modulus k X : ℤ) = 2 ^ (k + 130) - 2 ^ (k + 66) + (floorE k + X) * 2 ^ 64 - 1 := by
  have : 2 ^ (k + 66) < 2 ^ (k + 130) := Nat.pow_lt_pow_right one_lt_two (by omega)
  rw [modulus, cast_sub (by omega), cast_add, cast_sub this.le]; push_cast; rfl

/-- A.1 to A.5: the moduli. -/
theorem p_eq : (G.p : ℤ) = 2 ^ G.b - 2 ^ (G.b - 64) + (⌊(2 : ℝ) ^ (G.b - 130) * rexp 1⌋ + G.X) * 2 ^ 64 - 1 := by
  rw [Group.p, modulus_eq, floorE_eq hG, Group.b, Nat.add_sub_cancel, show G.k + 130 - 64 = G.k + 66 by omega]

/-- 2: the high and the low 64 bits are ones. -/
theorem shape : (2 ^ G.b ≤ G.p + 2 ^ (G.b - 64) ∧ G.p < 2 ^ G.b ∧ 2 ^ 64 ∣ G.p + 1) ∧ 2 ^ G.q % G.p = 1 :=
  (checks G hG).shape <| by rw [Group.p, modulus_eq, floorE, Int.natCast_div, cast_pow, cast_two]; ring

theorem q_eq : G.q = (G.p - 1) / 2 ∧ G.p = 2 * G.q + 1 := by
  have := (shape hG).1.2.2
  unfold Group.q; omega

/-- A: the moduli are safe primes if the numbers `q` are prime, and then `q` is the order of `g`. -/
theorem safePrime (hq : G.q.Prime) : SafePrime G.p ∧ Generates g G.p :=
  have h := prime_of_half hq (shape hG).1.2.2 (shape hG).2
  ⟨⟨_, (q_eq hG).2, isPrime_iff.2 h.1, isPrime_iff.2 hq⟩, h⟩

end

theorem safePrime_iff {p : ℕ} : SafePrime p ↔ p.Prime ∧ p ≠ 2 ∧ ((p - 1) / 2).Prime := by
  simp only [SafePrime, isPrime_iff]
  refine ⟨fun ⟨q, e, hp, hq⟩ => ⟨hp, by omega, by rwa [show (p - 1) / 2 = q by omega]⟩, fun ⟨hp, h2, hq⟩ => ?_⟩
  exact ⟨_, by have := hp.eq_two_or_odd; omega, hp, hq⟩

theorem lowest_iff {k X : ℕ} : Lowest k X ↔ IsLeast {Y | 0 < Y ∧ SafePrime (modulus k Y)} X := Iff.rfl

/-- 5.1: modulo a safe prime, the values in range are those of order `q` or `p - 1`, which is to say outside the
subgroup of two elements. -/
theorem inRange_iff {p q Y : ℕ} (e : p = 2 * q + 1) (hp : p.Prime) (hq : q.Prime) (h2 : q ≠ 2) (hY : 0 < Y ∧ Y < p) :
    InRange p Y ↔ orderOf (Y : ZMod p) = q ∨ orderOf (Y : ZMod p) = p - 1 := by
  have := Fact.mk hp
  have ne : (Y : ZMod p) ≠ 0 := fun z => absurd (le_of_dvd hY.1 ((ZMod.natCast_eq_zero_iff ..).1 z)) (by omega)
  have dvd : orderOf (Y : ZMod p) ∣ 2 * q := by simpa [e] using ZMod.orderOf_dvd_card_sub_one ne
  have small : InRange p Y ↔ ¬orderOf (Y : ZMod p) ∣ 2 := by
    have one : (Y : ZMod p) = 1 ↔ Y = 1 := by
      rw [← cast_one, ZMod.natCast_eq_natCast_iff', mod_eq_of_lt hY.2, mod_eq_of_lt hp.one_lt]
    have neg : (Y : ZMod p) = -1 ↔ Y + 1 = p := by
      rw [eq_neg_iff_add_eq_zero, ← cast_succ, ZMod.natCast_eq_zero_iff]
      exact ⟨fun h => le_antisymm hY.2 (le_of_dvd (succ_pos _) h), fun h => h.symm.dvd⟩
    rw [orderOf_dvd_iff_pow_eq_one, sq_eq_one_iff, one, neg, InRange]; omega
  rw [small, show p - 1 = 2 * q by omega]
  obtain ⟨a, b, ha, hb, e⟩ := (Nat.dvd_mul.1 dvd)
  rw [← e]
  have := hq.two_le
  have big (n) (h : 2 < n) : ¬n ∣ 2 := fun d => absurd (le_of_dvd two_pos d) (by omega)
  rcases (dvd_prime prime_two).1 ha with rfl | rfl <;> rcases (dvd_prime hq).1 hb with rfl | rfl
  · simp; omega
  · simp [big b (by omega)]
  · simp; omega
  · simp [big (2 * b) (by omega)]

/-! ## Codepoints and examples -/

theorem isFFDHE_iff (c : Codepoint) : isFFDHE c ↔ 256 ≤ c.toNat ∧ c.toNat ≤ 511 := by
  simp [isFFDHE, ← BitVec.toNat_inj, Nat.shiftRight_eq_div_pow]; omega

theorem values : groups.map (fun G => (G.value, G.b)) = [(256, 2048), (257, 3072), (258, 4096), (259, 6144), (260, 8192)] :=
  rfl

/-- 3.1: `Shorter p n` says that `p` has fewer than `n + 1` bits. -/
theorem shorter_iff {p n : ℕ} : Shorter p n ↔ p.size < n + 1 := by rw [Shorter, ← size_le, Nat.lt_succ_iff]

/-- 3: a client continues only with a public key in range and a prime of at least 768 bits. -/
theorem client_eq_none {offered : List Group} (h : offered ⊆ groups) {P m} (e : client offered P m = none) :
    m.signature ≠ some false ∧ InRange m.dh_p m.dh_Ys ∧ 768 ≤ m.dh_p.size := by
  unfold client at e
  split_ifs at e with a b c
  refine ⟨a, c, not_lt.1 fun short => ?_⟩
  rcases b with b | b
  · obtain ⟨G, hG, b⟩ := List.any_eq_true.1 b
    have ⟨⟨lo, _⟩, _⟩ := shape (h hG)
    have hk := (by decide : ∀ G ∈ groups, 767 ≤ G.k) G (h hG)
    have := Nat.pow_le_pow_right two_pos hk
    rw [← shorter_iff, Shorter, ← (of_decide_eq_true b).1] at short
    generalize 2 ^ 767 = M at *
    simp only [Group.b, show G.k + 130 - 64 = G.k + 66 by omega, pow_add] at lo
    omega
  · simp [P.must _ _ (shorter_iff.2 short)] at b

/-- 4: a server selects no FFDHE cipher suite if it accepts none of the FFDHE groups that the client offers. -/
theorem no_ffdhe {Suite : Type} (S : Server Suite) (h : ClientHello Suite) (some : h.offered ≠ [])
    (none : ∀ c ∈ h.offered, ¬S.group c) (s c) : ¬S.May h (.named s c) ∧ ¬S.May h (.custom s) :=
  ⟨fun m => none c m.2.2.2 m.2.2.1, fun m => some m.2.2⟩

/-- 6.1: the examples, where 23 is secp256r1 and 24 is secp384r1. -/
theorem preferred_examples :
    preferred (fun _ => true) [23, 257] = some 23 ∧ preferred (fun _ => true) [260, 24, 257, 23] = some 260 ∧
    preferred [24, 257].contains [260, 24, 257, 23] = some 24 := by decide

end Standards.Rfc7919Second
