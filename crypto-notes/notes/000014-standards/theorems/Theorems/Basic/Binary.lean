import Standards.Basic.Binary
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField

/-! Values as polynomials over GF(2), and a test that shows a modulus irreducible. -/
namespace Standards
open Polynomial
variable {n : ℕ}

/-- A bit as an element of GF(2). -/
def bit (b : Bool) : ZMod 2 := if b then 1 else 0

/-- The polynomial whose coefficient of `X^i` is bit `i` of `b`. -/
noncomputable def polynomial (b : BitVec n) : (ZMod 2)[X] := ∑ i : Fin n, monomial i (bit b[i])

theorem bit_xor (a b : Bool) : bit (a ^^ b) = bit a + bit b := by cases a <;> cases b <;> decide

theorem coeff_polynomial (b : BitVec n) (i : ℕ) : (polynomial b).coeff i = bit (b.getLsbD i) := by
  simp only [polynomial, finsetSum_coeff, coeff_monomial]
  by_cases h : i < n
  · rw [Finset.sum_eq_single ⟨i, h⟩ (by simp +contextual [Fin.ext_iff]) (by simp)]; simp [h]
  · rw [Finset.sum_eq_zero fun j _ => if_no (by omega) .., BitVec.getLsbD_of_ge _ _ (by omega)]; rfl

theorem polynomial_xor (a b : BitVec n) : polynomial (a ^^^ b) = polynomial a + polynomial b := by
  ext i; simp [coeff_polynomial, bit_xor]

theorem polynomial_zero : polynomial 0#n = 0 := by ext i; simp [coeff_polynomial, bit]

theorem degree_polynomial (b : BitVec n) : (polynomial b).degree < n :=
  (degree_lt_iff_coeff_zero ..).2 fun i hi => by rw [coeff_polynomial, BitVec.getLsbD_of_ge _ _ hi]; rfl

theorem polynomial_injective : Function.Injective (polynomial (n := n)) := fun a b h =>
  BitVec.eq_of_getLsbD_eq fun i _ => by
    have := congrArg (coeff · i) h
    simp only [coeff_polynomial] at this
    revert this; cases a.getLsbD i <;> cases b.getLsbD i <;> decide

theorem exists_polynomial {p : (ZMod 2)[X]} (h : p.degree < n) : ∃ b : BitVec n, polynomial b = p := by
  refine ⟨(BitVec.ofBoolListLE (List.ofFn fun i : Fin n => p.coeff i = 1)).cast (by simp), ?_⟩
  ext i
  by_cases hi : i < n
  · have (x : ZMod 2) : bit (x = 1) = x := by revert x; decide
    rw [coeff_polynomial, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]; simp [hi, this]
  · rw [coeff_polynomial, BitVec.getLsbD_of_ge _ _ (by omega), (degree_lt_iff_coeff_zero ..).1 h i (by omega)]; rfl

theorem polynomial_twoPow {i : ℕ} (h : i < n) : polynomial (.twoPow n i) = X ^ i := by
  ext j; by_cases e : j = i <;> simp [coeff_polynomial, coeff_X_pow, BitVec.getLsbD_twoPow, bit, e, h, @eq_comm _ i]

/-- The polynomial `x₀ + x₁ X + x₂ X² + …` of the string `x₀ x₁ x₂ …`. -/
noncomputable def polynomialOfBits (x : Bits) : (ZMod 2)[X] := ∑ i : Fin x.length, monomial i (bit x[i])

theorem coeff_polynomialOfBits (x : Bits) (i : ℕ) : (polynomialOfBits x).coeff i = bit (x[i]?.getD false) := by
  simp only [polynomialOfBits, finsetSum_coeff, coeff_monomial]
  by_cases h : i < x.length
  · rw [Finset.sum_eq_single ⟨i, h⟩ (by simp +contextual [Fin.ext_iff]) (by simp)]; simp [h]
  · rw [Finset.sum_eq_zero fun j _ => if_no (by omega) .., List.getElem?_eq_none (by omega)]; rfl

/-- The modulus `X^n + r`. -/
noncomputable def modulus (r : BitVec n) : (ZMod 2)[X] := X ^ n + polynomial r

theorem monic_modulus (r : BitVec n) : (modulus r).Monic := monic_X_pow_add (degree_polynomial r)

theorem degree_modulus (r : BitVec n) : (modulus r).degree = n := by
  rw [modulus, degree_add_eq_left_of_degree_lt] <;> simp [degree_polynomial]

/-- A value as an element of the quotient by the modulus. -/
noncomputable def residue (r b : BitVec n) : AdjoinRoot (modulus r) := .mk _ (polynomial b)

theorem residue_bijective (r : BitVec n) : Function.Bijective (residue r) := by
  refine ⟨fun a b h => polynomial_injective (sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt (AdjoinRoot.mk_eq_mk.1 h) ?_)),
    fun y => ?_⟩
  · exact degree_modulus r ▸ (degree_sub_le ..).trans_lt (max_lt (degree_polynomial a) (degree_polynomial b))
  · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
    obtain ⟨b, hb⟩ := exists_polynomial (degree_modulus r ▸ degree_modByMonic_lt p (monic_modulus r))
    exact ⟨b, by rw [residue, hb, AdjoinRoot.mk_eq_mk, modByMonic_eq_sub_mul_div]; simp⟩

theorem residue_xor (r a b : BitVec n) : residue r (a ^^^ b) = residue r a + residue r b := by
  simp [residue, polynomial_xor]

theorem residue_double (r b : BitVec n) : residue r (double r b) = AdjoinRoot.root _ * residue r b := by
  have : X * polynomial b = polynomial (b <<< 1) + C (bit b.msb) * X ^ n := by
    ext i
    rw [coeff_add, coeff_C_mul, coeff_X_pow, coeff_polynomial, BitVec.getLsbD_shiftLeft, BitVec.msb_eq_getLsbD_last]
    rcases i with _ | i
    · rcases n with _ | n <;> simp [bit]
    · rw [coeff_X_mul, coeff_polynomial]
      rcases Nat.lt_trichotomy (i + 1) n with h | rfl | h
      · simp [h, h.ne]
      · simp [bit]
      · simp [h.ne', h.not_gt, BitVec.getLsbD_of_ge b i (by omega), bit]
  rw [residue, residue, ← AdjoinRoot.mk_X, ← map_mul, this, AdjoinRoot.mk_eq_mk, double]
  cases b.msb
  · simp [bit]
  · refine ⟨1, ?_⟩
    simp only [bit, ↓reduceIte, polynomial_xor, modulus, C_1, CharTwo.sub_eq_add]
    linear_combination (polynomial (b <<< 1)) * CharTwo.two_eq_zero (R := (ZMod 2)[X])

theorem residue_multiple (r b : BitVec n) (c k : ℕ) :
    residue r (multiple r b c k) = residue r b * .mk _ (polynomial (.ofNat k c)) := by
  induction k generalizing b c with
  | zero => simp [multiple, residue, polynomial_zero, Subsingleton.elim (BitVec.ofNat 0 c) 0#0]
  | succ k ih =>
    have : polynomial (.ofNat (k + 1) c) = C (bit (c % 2 = 1)) + X * polynomial (.ofNat k (c / 2)) := by
      ext i
      rcases i with _ | i <;>
        simp [coeff_polynomial, coeff_X_mul, coeff_C, BitVec.getLsbD_ofNat, Nat.testBit_succ, Nat.testBit_zero,
          -BitVec.getLsbD_eq_getElem]
    rw [multiple, residue_xor, ih, residue_double, this, map_add, map_mul, AdjoinRoot.mk_X]
    split <;> simp [*, bit, residue, polynomial_zero] <;> ring

theorem residue_mul (r b c : BitVec n) : residue r (multiple r b c.toNat n) = residue r b * residue r c := by
  rw [residue_multiple, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl

theorem polynomial_mul (r b c : BitVec n) :
    polynomial (multiple r b c.toNat n) = polynomial b * polynomial c %ₘ modulus r := by
  refine ((modByMonic_eq_self_iff (monic_modulus r)).2 (degree_modulus r ▸ degree_polynomial _)).symm.trans ?_
  exact modByMonic_eq_of_dvd_sub (monic_modulus r) (AdjoinRoot.mk_eq_mk.1 ((residue_mul ..).trans (map_mul ..).symm))

/-- `x^(2^k)`. -/
def frobenius (r : BitVec n) : ℕ → BitVec n
  | 0 => double r 1
  | k + 1 => let a := frobenius r k; multiple r a a.toNat n

theorem residue_one (r : BitVec n) (hn : 0 < n) : residue r 1 = 1 := by
  have : polynomial (1 : BitVec n) = 1 := by
    ext i; by_cases h : i = 0 <;> simp [coeff_polynomial, coeff_one, BitVec.getLsbD_one, bit, h, hn]
  rw [residue, this, map_one]

theorem residue_frobenius (r : BitVec n) (hn : 0 < n) (k : ℕ) :
    residue r (frobenius r k) = .mk _ (X ^ 2 ^ k) := by
  induction k with
  | zero => rw [frobenius, residue_double, residue_one r hn]; simp
  | succ k ih => simp only [frobenius, residue_mul, ih, ← map_mul, ← pow_add, pow_succ, mul_two]

/-- Rabin's test, for a degree `n` whose proper divisors all divide `n'`. -/
theorem irreducible_modulus (r y : BitVec n) (n' : ℕ) (hn : 0 < n) (divisors : ∀ d ≤ n, d ∣ n → d = n ∨ d ∣ n')
    (h₁ : frobenius r n = frobenius r 0) (h₂ : multiple r y (frobenius r n' ^^^ frobenius r 0).toNat n = 1) :
    Irreducible (modulus r) := by
  have deg : (modulus r).natDegree = n := natDegree_eq_of_degree_eq_some (degree_modulus r)
  obtain ⟨g, monic, irr, dvd⟩ := exists_monic_irreducible_factor (modulus r)
    (not_isUnit_of_natDegree_pos _ (by omega))
  have card : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have h₁ := congrArg (residue r) h₁
  have h₂ := congrArg (residue r) h₂
  simp only [residue_mul, residue_xor, residue_frobenius r hn, residue_one r hn, pow_zero, pow_one] at h₁ h₂
  have d := irr.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (n := n)
    (by rw [card]; exact dvd.trans (AdjoinRoot.mk_eq_mk.1 h₁))
  rcases divisors _ (Nat.le_of_dvd hn d) d with e | d'
  · rwa [eq_of_monic_of_dvd_of_natDegree_le monic (monic_modulus r) dvd (by omega)]
  · have g₁ := irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.1 d'
    rw [card, CharTwo.sub_eq_add] at g₁
    rw [residue, ← map_add, ← map_mul, ← map_one (AdjoinRoot.mk _), AdjoinRoot.mk_eq_mk] at h₂
    exact absurd (isUnit_of_dvd_one (by simpa using dvd_sub (g₁.mul_left (polynomial y)) (dvd.trans h₂))) irr.not_isUnit

/-- With an irreducible modulus, the values are Mathlib's field of `2^n` elements. -/
theorem exists_galoisField (r : BitVec n) (irr : Irreducible (modulus r)) :
    ∃ φ : BitVec n ≃ GaloisField 2 n,
      ∀ b c, φ (b ^^^ c) = φ b + φ c ∧ φ (multiple r b c.toNat n) = φ b * φ c := by
  have := Fact.mk irr
  let e := Equiv.ofBijective _ (residue_bijective r)
  have card : Nat.card (AdjoinRoot (modulus r)) = 2 ^ n := by
    rw [← Nat.card_congr e, Nat.card_congr (⟨BitVec.toFin, .ofFin, fun _ => rfl, fun _ => rfl⟩ : BitVec n ≃ _), Nat.card_fin]
  have ψ := GaloisField.algEquivGaloisField 2 n card
  exact ⟨e.trans ψ.toEquiv, fun b c => by simp [e, residue_xor, residue_mul]⟩

end Standards
