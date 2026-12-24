import ConcreteGap.Extraction.Field
import Shared.Algebra.Polynomial.Factorization

/-!
# A test of irreducibility that the kernel can run

This is Rabin's test. A polynomial of degree `m` is irreducible if each of its roots `ϑ` returns to itself after `m` squarings,
and not after `m / p` squarings for a prime `p`. The test writes a polynomial over `F₂` as the number with the same binary
digits, so that addition is XOR and squaring spreads the digits apart. The inner loops use recursors and the primitive
operations on numbers, which the kernel runs fastest.
-/

noncomputable section
namespace ConcreteGap.Modulus
open Complexity Finset Polynomial

/-- A number of 4096 digits, in which runs of `2 ^ k` ones and zeros alternate. -/
def alternating (k : ℕ) : ℕ := 1 <<< 4096 / (1 <<< 2 ^ k + 1)

/-- Moves the digit `i` of a number below `2 ^ 2 ^ k` to the place `2 i`, for `k ≤ 11`. -/
def spread (k : ℕ) : ℕ → ℕ :=
  k.rec id fun k rest a => rest ((a.xor (a.shiftLeft (2 ^ k))).land (alternating k))

/-- The product of `a` with the polynomial that has the given exponents. -/
def timesSparse (a : ℕ) (exponents : List ℕ) : ℕ := exponents.rec 0 fun k _ rest => (a.shiftLeft k).xor rest

/-- Replaces `X ^ P.degree` by the lower terms of `P`, once. -/
def reduce (P : Modulus) (a : ℕ) : ℕ := (a.mod (2 ^ P.degree)).xor (timesSparse (a.shiftRight P.degree) P.lower)

/-- The polynomial `X ^ 2 ^ k` modulo `P`, unless three reductions do not suffice at some step. -/
def squarings (P : Modulus) : ℕ → Option ℕ
  | 0 => some 2
  | k + 1 => (squarings P k).bind fun a =>
    bif a.blt (2 ^ P.degree) then some (P.reduce (P.reduce (P.reduce (spread 11 a)))) else none

/-- The binary form of Euclid's algorithm reaches 1 within the given number of steps. -/
def coprime (steps : ℕ) : ℕ → ℕ → Bool :=
  steps.rec (fun _ _ => false) fun _ next a b =>
    bif (a.mod 2).beq 0 then next (a.div 2) b
    else bif a.beq 1 then true
    else bif a.blt b then next (a.xor b) a
    else next (a.xor b) b

/-- Rabin's test. -/
def check (P : Modulus) : Bool :=
  decide (0 ∈ P.lower ∧ P.lower.Nodup ∧ ∀ k ∈ P.lower, k < P.degree) && P.degree.ble 2048 &&
  P.squarings P.degree == some 2 &&
  (List.range (P.degree + 1)).all fun p =>
    !(P.degree % p).beq 0 || p.blt 2 || (List.range p).any (fun k => Nat.ble 2 k && (p % k).beq 0) ||
      (P.squarings (P.degree / p)).any fun a => coprime (4 * P.degree + 4) (a ^^^ 2) (2 ^ P.degree ^^^ timesSparse 1 P.lower)

/-! ## What the operations mean -/

theorem spread_succ (k a : ℕ) : spread (k + 1) a = spread k ((a ^^^ a <<< 2 ^ k) &&& alternating k) := rfl

theorem timesSparse_cons (a k : ℕ) (l : List ℕ) : timesSparse a (k :: l) = a <<< k ^^^ timesSparse a l := rfl

theorem reduce_eq (P : Modulus) (a : ℕ) : P.reduce a = a % 2 ^ P.degree ^^^ timesSparse (a >>> P.degree) P.lower := rfl

theorem coprime_succ (n a b : ℕ) : coprime (n + 1) a b = bif (a % 2).beq 0 then coprime n (a / 2) b
    else bif a.beq 1 then true else bif a.blt b then coprime n (a ^^^ b) a else coprime n (a ^^^ b) b := rfl

theorem spread_two_pow {i : ℕ} (small : i < 2048) : spread 11 (2 ^ i) = 2 ^ (2 * i) :=
  have all : (List.range 2048).all (fun i => (spread 11 (2 ^ i)).beq (2 ^ (2 * i))) = true := by decide +kernel
  Nat.eq_of_beq_eq_true (List.all_eq_true.1 all i (List.mem_range.2 small))

section
variable {L : Type} [Field L] (ϑ : L)

/-- The value at `ϑ` of the polynomial whose coefficients are the digits of `a`. -/
def valueAt (a : ℕ) : L := Nat.ofDigits ϑ (Nat.digits 2 a)

@[simp] theorem valueAt_zero : valueAt ϑ 0 = 0 := by rw [valueAt, Nat.digits_zero, Nat.ofDigits]

theorem valueAt_eq (a : ℕ) : valueAt ϑ a = (a % 2 : ℕ) + ϑ * valueAt ϑ (a / 2) := by
  by_cases h : a = 0
  · simp [h]
  · rw [valueAt, Nat.digits_def' one_lt_two (by omega), Nat.ofDigits, valueAt]

@[simp] theorem valueAt_one : valueAt ϑ 1 = 1 := by rw [valueAt_eq]; simp

theorem valueAt_shiftLeft (a k : ℕ) : valueAt ϑ (a <<< k) = ϑ ^ k * valueAt ϑ a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.shiftLeft_succ, valueAt_eq, Nat.mul_mod_right, Nat.mul_div_cancel_left _ Nat.two_pos, ih]
    push_cast
    ring

theorem valueAt_two_pow (k : ℕ) : valueAt ϑ (2 ^ k) = ϑ ^ k := by
  rw [← Nat.one_shiftLeft, valueAt_shiftLeft, valueAt_one, mul_one]

theorem valueAt_two : valueAt ϑ 2 = ϑ := by simpa using valueAt_two_pow ϑ 1

theorem low_xor_high (a k : ℕ) : a % 2 ^ k ^^^ (a >>> k) <<< k = a := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rcases lt_or_ge i k with h | h
  · simp [h, Nat.not_le.2 h]
  · simp [h, Nat.not_lt.2 h]

variable {ϑ} [CharP L 2]

theorem valueAt_xor (a b : ℕ) : valueAt ϑ (a ^^^ b) = valueAt ϑ a + valueAt ϑ b := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    by_cases h : a = 0
    · simp [h]
    have last : (((a ^^^ b) % 2 : ℕ) : L) = (a % 2 : ℕ) + (b % 2 : ℕ) := by
      rw [show (a ^^^ b) % 2 = a % 2 ^^^ b % 2 from Nat.xor_mod_two_pow (n := 1)]
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
        simp [ha, hb, CharTwo.add_self_eq_zero]
    rw [valueAt_eq, Nat.xor_div_two, ih _ (by omega), last, valueAt_eq ϑ a, valueAt_eq ϑ b]
    ring

theorem valueAt_timesSparse (a : ℕ) (l : List ℕ) :
    valueAt ϑ (timesSparse a l) = (l.map (ϑ ^ ·)).sum * valueAt ϑ a := by
  induction l with
  | nil => simp [show timesSparse a [] = 0 from rfl]
  | cons k l ih => rw [timesSparse_cons, valueAt_xor, valueAt_shiftLeft, ih, List.map_cons, List.sum_cons, add_mul]

theorem spread_xor (k a b : ℕ) : spread k (a ^^^ b) = spread k a ^^^ spread k b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    rw [spread_succ, spread_succ, spread_succ, ← ih, ← Nat.and_xor_distrib_right, Nat.shiftLeft_xor_distrib]
    congr 2
    ac_rfl

/-- Squaring is linear, so it is enough to test it on the monomials. -/
theorem valueAt_spread {k m : ℕ} (digits : ∀ i < m, spread k (2 ^ i) = 2 ^ (2 * i)) {a : ℕ} (small : a < 2 ^ m) :
    valueAt ϑ (spread k a) = valueAt ϑ a ^ 2 := by
  have zero : spread k 0 = 0 := by simpa using spread_xor k 0 0
  induction m generalizing a with
  | zero => simp [show a = 0 by omega, zero]
  | succ m ih =>
    have high : valueAt ϑ (spread k ((a >>> m) <<< m)) = valueAt ϑ ((a >>> m) <<< m) ^ 2 := by
      have : a >>> m < 2 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul small
      obtain h | h : a >>> m = 0 ∨ a >>> m = 1 := Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.le_of_lt_succ this)
      · simp [h, zero]
      · rw [h, Nat.one_shiftLeft, digits m (by omega), valueAt_two_pow, valueAt_two_pow, pow_mul']
    rw [← low_xor_high a m, spread_xor, valueAt_xor, valueAt_xor, high,
      ih (fun i hi => digits i (by omega)) (Nat.mod_lt _ (by positivity)), CharTwo.add_sq]

variable {P : Modulus} (root : ϑ ^ P.degree + (P.lower.map (ϑ ^ ·)).sum = 0)
include root

theorem valueAt_reduce (a : ℕ) : valueAt ϑ (P.reduce a) = valueAt ϑ a := by
  conv_rhs => rw [← low_xor_high a P.degree]
  rw [reduce_eq, valueAt_xor, valueAt_xor, valueAt_timesSparse, valueAt_shiftLeft, CharTwo.add_eq_zero.1 root]

theorem valueAt_squarings (low : P.degree ≤ 2048) {k a : ℕ} (h : P.squarings k = some a) : valueAt ϑ a = ϑ ^ 2 ^ k := by
  induction k generalizing a with
  | zero => cases h; simp [valueAt_two]
  | succ k ih =>
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
    cases small : b.blt (2 ^ P.degree) <;> rw [small] at h
    · cases h
    rw [← Option.some.inj h, valueAt_reduce root, valueAt_reduce root, valueAt_reduce root,
      valueAt_spread (fun _ lt => spread_two_pow (lt.trans_le low)) (Nat.blt_eq.mp small), ih hb, ← pow_mul, pow_succ]

omit root

theorem no_common_root (nonzero : ϑ ≠ 0) {n a b : ℕ} (h : coprime n a b = true) (ha : valueAt ϑ a = 0)
    (hb : valueAt ϑ b = 0) : False := by
  induction n generalizing a b with
  | zero => cases h
  | succ n ih =>
    have sum : valueAt ϑ (a ^^^ b) = 0 := by rw [valueAt_xor, ha, hb, add_zero]
    simp only [coprime_succ, cond_eq_ite, Nat.beq_eq] at h
    split_ifs at h with even one
    · rw [valueAt_eq, even] at ha
      exact ih h (by simpa [nonzero] using ha) hb
    · simp [one] at ha
    · exact ih h sum ha
    · exact ih h sum hb

end

/-- **The test is sound.** -/
theorem isField_of_check {P : Modulus} (h : P.check = true) : P.IsField := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Nat.beq_eq, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, Nat.blt_eq, Nat.ble_eq, Option.any_eq_true] at h
  obtain ⟨⟨⟨⟨constant, nodup, lower⟩, low⟩, returns⟩, notEarlier⟩ := h
  have pos := lower 0 constant
  -- Let `ϑ` be a root of an irreducible factor `g`.
  obtain ⟨g, -, irreducible, divides⟩ :=
    exists_monic_irreducible_factor P.poly (not_isUnit_of_natDegree_pos _ (P.natDegree_poly.symm ▸ pos))
  have : Fact (Irreducible g) := ⟨irreducible⟩
  obtain ⟨ϑ, rootOfFactor⟩ : ∃ ϑ : AdjoinRoot g, aeval ϑ g = 0 := ⟨.root g, by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]⟩
  have : CharP (AdjoinRoot g) 2 := charP_of_injective_algebraMap' F2 2
  have exponents : {i ∈ range P.degree | i ∈ P.lower} = P.lower.toFinset := by ext i; simpa using lower i
  have root' : ϑ ^ P.degree + ∑ i ∈ P.lower.toFinset, ϑ ^ i = 0 := by
    obtain ⟨c, hc⟩ := divides
    simpa [poly, exponents, rootOfFactor] using congrArg (aeval ϑ) hc
  have root : ϑ ^ P.degree + (P.lower.map (ϑ ^ ·)).sum = 0 := by rwa [List.sum_toFinset _ nodup] at root'
  have nonzero : ϑ ≠ 0 := fun zero => by simp [zero, zero_pow_eq, pos.ne', constant] at root'
  have period (n : ℕ) : ϑ ^ 2 ^ n = ϑ ↔ g.natDegree ∣ n := by
    simpa using FiniteField.pow_card_pow_eq_self_iff_of_aeval_eq_zero irreducible rootOfFactor n
  -- The degree of `g` divides that of `P`, and the quotient has no prime factor.
  obtain ⟨c, hc⟩ := (period P.degree).1 (by rw [← valueAt_squarings root low returns, valueAt_two])
  obtain rfl : c = 1 := by
    by_contra ne
    obtain ⟨p, prime, c, rfl⟩ := Nat.exists_prime_and_dvd ne
    have degree : P.degree = p * (g.natDegree * c) := by rw [hc]; ring
    rcases notEarlier p (Nat.lt_succ_of_le (Nat.le_of_dvd pos ⟨_, degree⟩)) with ((h | h) | ⟨k, lt, le, h⟩) | ⟨a, ha, h⟩
    · rw [degree, Nat.mul_mod_right] at h
      cases h
    · exact absurd prime.two_le (by omega)
    · have := prime.eq_one_or_self_of_dvd k (Nat.dvd_of_mod_eq_zero h)
      omega
    · refine no_common_root nonzero h ?_ ?_
      · rw [valueAt_xor, valueAt_squarings root low ha, valueAt_two,
          (period _).2 ⟨c, by rw [degree, Nat.mul_div_cancel_left _ prime.pos]⟩, CharTwo.add_self_eq_zero]
      · rwa [valueAt_xor, valueAt_two_pow, valueAt_timesSparse, valueAt_one, mul_one]
  exact (associated_of_dvd_of_natDegree_le divides P.monic.ne_zero (by rw [natDegree_poly]; omega)).irreducible irreducible

end ConcreteGap.Modulus
