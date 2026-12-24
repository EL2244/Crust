import Vrf.Math.GF
/-! # Carry-less products from integer products

Two numbers whose bits sit at every fifth place have an integer product in which at most 13 terms meet at one place.
So carries stay in the gaps. -/
namespace VrfRefine.Primitives
open Polynomial Finset Vrf.Math

/-- Digits below 32 at the places r modulo 5 do not meet. -/
theorem digits_lt (f : ℕ → ℕ) (r : ℕ) (hr : r < 5) (h : ∀ p, f p < 32) (h0 : ∀ p, p % 5 ≠ r → f p = 0) (m : ℕ) :
    ∑ p ∈ range (5 * m + r), f p * 2 ^ p < 2 ^ (5 * m + r) := by
  induction m with
  | zero => rw [sum_eq_zero fun p hp => by rw [h0 p (by simp at hp; omega), zero_mul]]; positivity
  | succ m ih =>
    rw [show 5 * (m + 1) + r = 5 * m + r + 5 by ring]
    simp only [sum_range_succ, h0 (5 * m + r + 1) (by omega), h0 (5 * m + r + 1 + 1) (by omega), zero_mul, add_zero,
      h0 (5 * m + r + 1 + 1 + 1) (by omega), h0 (5 * m + r + 1 + 1 + 1 + 1) (by omega)]
    have := Nat.mul_le_mul_right (2 ^ (5 * m + r)) (Nat.le_of_lt_succ (h (5 * m + r)))
    rw [pow_add _ _ 5]; omega
theorem digits_bit (f : ℕ → ℕ) (r : ℕ) (hr : r < 5) (h : ∀ p, f p < 32) (h0 : ∀ p, p % 5 ≠ r → f p = 0) (p n : ℕ) (hp : p % 5 = r) :
    bit (∑ q ∈ range (p + 1 + n), f q * 2 ^ q) p = f p := by
  have low := digits_lt f r hr h h0 (p / 5)
  rw [show 5 * (p / 5) + r = p by omega] at low
  have e : ∑ q ∈ range (p + 1 + n), f q * 2 ^ q =
      2 ^ p * (f p + 2 * ∑ q ∈ range n, f (p + 1 + q) * 2 ^ q) + ∑ q ∈ range p, f q * 2 ^ q := by
    rw [sum_range_add, sum_range_succ, mul_add, mul_sum, mul_sum, add_comm (∑ q ∈ range p, _), add_right_comm, mul_comm (f p)]
    congr 2; exact sum_congr rfl fun q _ => by ring
  rw [e, bit, Nat.testBit_two_pow_mul_add _ low, if_neg (lt_irrefl p), Nat.sub_self, Nat.testBit_zero, Nat.add_mul_mod_self_left,
    ← ZMod.natCast_mod (f p) 2]
  rcases Nat.mod_two_eq_zero_or_one (f p) with c | c <;> simp [c]

/-- The bits of x sit below 64, at places i modulo 5. -/
def Comb (x i : ℕ) : Prop := ∀ s, x.testBit s → s < 64 ∧ s % 5 = i
/-- The bits of x as a polynomial over ℕ. -/
noncomputable def natPoly (x : ℕ) : ℕ[X] := ∑ s ∈ range (x.log2 + 1), monomial s (x.testBit s).toNat
theorem coeff_natPoly (x s : ℕ) : (natPoly x).coeff s = (x.testBit s).toNat := by
  simp only [natPoly, finsetSum_coeff, coeff_monomial, sum_ite_eq', mem_range]
  split
  · rfl
  · rw [Nat.testBit_lt_two_pow (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]; rfl
theorem map_natPoly (x : ℕ) : (natPoly x).map (Nat.castRingHom (ZMod 2)) = poly x := by
  ext s; rw [coeff_map, coeff_natPoly, coeff_poly, bit]; cases x.testBit s <;> simp
theorem sum_bits (x n : ℕ) : ∑ s ∈ range n, (x.testBit s).toNat * 2 ^ s = x % 2 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [sum_range_succ, ih, Nat.mod_pow_succ, Nat.toNat_testBit, mul_comm]
theorem eval_natPoly (x : ℕ) : (natPoly x).eval 2 = x := by
  simp only [natPoly, eval_finsetSum, eval_monomial]
  rw [sum_bits, Nat.mod_eq_of_lt Nat.lt_log2_self]
theorem comb_product {x y i j : ℕ} (hx : Comb x i) (hy : Comb y j) (p : ℕ) :
    (p % 5 = (i + j) % 5 → bit (x * y) p = (poly x * poly y).coeff p) ∧
    (128 ≤ p ∨ p % 5 ≠ (i + j) % 5 → (poly x * poly y).coeff p = 0) := by
  set f := (natPoly x * natPoly y).coeff with hf
  have cast : (poly x * poly y).coeff p = f p := by rw [← map_natPoly, ← map_natPoly, ← Polynomial.map_mul, coeff_map]; rfl
  have sum : ∀ q, f q = ∑ s ∈ range (q + 1), (x.testBit s).toNat * (y.testBit (q - s)).toNat := fun q => by
    rw [hf, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp only [coeff_natPoly]
  have zero : ∀ q, 128 ≤ q ∨ q % 5 ≠ (i + j) % 5 → f q = 0 := fun q hq => by
    rw [sum]
    refine sum_eq_zero fun s hs => ?_
    cases ex : x.testBit s
    · simp
    cases ey : y.testBit (q - s)
    · simp
    have := hx s ex; have := hy _ ey; simp at hs; omega
  have small : ∀ q, f q < 32 := fun q => by
    rw [sum]
    calc _ ≤ ∑ s ∈ range (q + 1), if s < 64 ∧ s % 5 = i % 5 then 1 else 0 := sum_le_sum fun s _ => by
          cases ex : x.testBit s
          · simp
          · rw [if_pos (by have := hx s ex; omega)]; cases y.testBit (q - s) <;> simp
      _ ≤ ((range 64).filter (· % 5 = i % 5)).card := by
          rw [sum_boole]; exact card_le_card fun s => by simp
      _ < 32 := by
          have : ∀ r < 5, ((range 64).filter (· % 5 = r)).card < 32 := by decide
          exact this _ (Nat.mod_lt _ (by omega))
  refine ⟨fun hp => ?_, fun hp => by rw [cast, zero p hp, Nat.cast_zero]⟩
  have e : x * y = ∑ q ∈ range (p + 1 + (natPoly x * natPoly y).natDegree), f q * 2 ^ q := by
    rw [← eval_eq_sum_range' (by omega), eval_mul, eval_natPoly, eval_natPoly]
  rw [e, cast]
  exact digits_bit f _ (Nat.mod_lt _ (by omega)) small (fun q hq => zero q (.inr hq)) p _ hp
end VrfRefine.Primitives
