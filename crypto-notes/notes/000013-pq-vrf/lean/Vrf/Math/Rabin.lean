import Vrf.Math.GF
/-! # Rabin's test of irreducibility over F_2, run by the kernel -/
namespace Vrf.Math
open Polynomial Faest

/-- Makes the kernel compute a word before it is used. -/
def force (a : ℕ) (k : ℕ → ℕ) : ℕ := match a with | 0 => k 0 | a + 1 => k (a + 1)
theorem force_eq (a : ℕ) (k : ℕ → ℕ) : force a k = k a := by cases a <;> rfl
/-- Horner's rule for the product of `a` and the low `i` bits of `b`, modulo `m` of degree `n`. -/
def hornerBits (m n a b : ℕ) : ℕ → ℕ → ℕ
  | 0, c => c
  | i + 1, c => force ((c <<< 1 ^^^ if c.testBit (n - 1) then m else 0) ^^^ if b.testBit i then a else 0) (hornerBits m n a b i)
def mulMod (m n a b : ℕ) : ℕ := hornerBits m n a b (b.log2 + 1) 0
theorem poly_two : poly 2 = X := by simpa using poly_two_pow 1
theorem dvd_horner (m n a b i c : ℕ) : poly m ∣ poly (hornerBits m n a b i c) - (poly c * X ^ i + poly a * poly (b % 2 ^ i)) := by
  induction i generalizing c with
  | zero => simp [hornerBits, Nat.mod_one, poly_zero]
  | succ i ih =>
    have e : poly (b % 2 ^ (i + 1)) = poly (b % 2 ^ i) + if b.testBit i then X ^ i else 0 := by
      ext j
      simp only [coeff_add, coeff_poly, bit, Nat.testBit_mod_two_pow, apply_ite (coeff · j), coeff_X_pow, coeff_zero]
      rcases lt_trichotomy j i with h | rfl | h
      · simp [h, h.ne, h.le, Nat.lt_succ_iff]
      · simp
      · simp [h.ne', h.le.not_gt, Nat.lt_succ_iff, h.not_ge]
    rw [hornerBits, force_eq, e]
    have h : poly m ∣ (if c.testBit (n - 1) then poly m else 0) * X ^ i := by split <;> simp
    refine (congrArg _ ?_).mp ((ih ((c <<< 1 ^^^ if c.testBit (n - 1) then m else 0) ^^^ if b.testBit i then a else 0)).add h)
    rw [poly_xor, poly_xor, poly_shiftLeft, apply_ite poly, apply_ite poly, poly_zero]
    cases b.testBit i <;> cases c.testBit (n - 1) <;> simp <;> ring
theorem dvd_mulMod (m n a b : ℕ) : poly m ∣ poly (mulMod m n a b) - poly a * poly b := by
  simpa [mulMod, poly_zero, Nat.mod_eq_of_lt Nat.lt_log2_self] using dvd_horner m n a b (b.log2 + 1) 0
/-- X^(2^k) modulo m. -/
def frob (m n : ℕ) : ℕ → ℕ
  | 0 => 2
  | k + 1 => force (frob m n k) fun a => mulMod m n a a
theorem dvd_frob (m n k : ℕ) : poly m ∣ poly (frob m n k) - X ^ 2 ^ k := by
  induction k with
  | zero => simp [frob, poly_two]
  | succ k ih =>
    have := (dvd_mulMod m n (frob m n k) (frob m n k)).add (ih.mul_left (poly (frob m n k) + X ^ 2 ^ k))
    rw [frob, force_eq, pow_succ, pow_mul]
    convert this using 1; ring
/-- Rabin's test. Each proper divisor of the degree divides some `k` of `l`, which comes with the inverse of `X^(2^k) - X`. -/
theorem rabin {m n : ℕ} (h : m ≠ 0) (hn : m.log2 = n) (pos : 0 < n) (top : frob m n n = 2) (l : List (ℕ × ℕ))
    (hl : ∀ d < n, d ∣ n → ∃ k ∈ l, d ∣ k.1) (c : ∀ k ∈ l, mulMod m n (frob m n k.1 ^^^ 2) k.2 = 1) : Irreducible (poly m) := by
  have hm := hn ▸ poly_isMonicOfDegree h
  obtain ⟨g, hg, hi, hd⟩ := exists_monic_irreducible_factor (poly m) (not_isUnit_of_natDegree_pos _ (hm.natDegree_eq ▸ pos))
  have key := fun k => hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := k)
  simp only [Nat.card_zmod] at key
  have dn : g.natDegree ∣ n := (key n).2 (hd.trans (dvd_sub_comm.1 (by simpa [top, poly_two] using dvd_frob m n n)))
  rcases (Nat.le_of_dvd pos dn).lt_or_eq with lt | e
  · obtain ⟨k, hk, dk⟩ := hl _ lt dn
    have h1 := ((key _).1 dk).add (hd.trans (dvd_frob m n k.1))
    have h2 := hd.trans (dvd_mulMod m n (frob m n k.1 ^^^ 2) k.2)
    rw [c k hk, poly_one, poly_xor, poly_two, ← CharTwo.sub_eq_add (x := poly _)] at h2
    refine absurd (isUnit_of_dvd_one ?_) hi.not_isUnit
    convert h2.add (h1.mul_right (poly k.2)) using 1; ring
  · rwa [eq_of_monic_of_dvd_of_natDegree_le hg hm.monic hd (by rw [e, hm.natDegree_eq])]

/-- X^320 + X^4 + X^3 + X + 1 as a word. -/
def m320 : ℕ := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000001b
theorem check_top : frob m320 320 320 = 2 := by decide +kernel
theorem check_low : ∀ k ∈ [(160, 0x72a0c72622778f0affb85ac069d6476c0141112698d41002967fb9a4a064716d388351ee7a5451),
    (64, 0xc97c1e31a02ff9383d9fa978309b646fa32efefb966b78151f9a72f70fb36de98f0570c41d43be33)],
    mulMod m320 320 (frob m320 320 k.1 ^^^ 2) k.2 = 1 := by decide +kernel
theorem log2_m320 : m320.log2 = 320 := by decide +kernel
theorem m320_ne : m320 ≠ 0 := by decide +kernel
theorem m320_eq : m320 = 1 <<< 320 ^^^ 1 <<< 4 ^^^ 1 <<< 3 ^^^ 2 ^^^ 1 := by decide +kernel
theorem irreducible_m320 : Irreducible (poly m320) :=
  rabin m320_ne log2_m320 (by decide) check_top _ (by decide +kernel) check_low
end Vrf.Math
