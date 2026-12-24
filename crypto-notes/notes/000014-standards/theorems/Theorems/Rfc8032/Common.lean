import Standards.Rfc8032
import Theorems.Basic
import Theorems.Rfc7748.Curves

/-! RFC 8032: what the proofs for the two curves share. -/
namespace Standards.Rfc8032

/-- The group equation of 5.1.7 and 5.2.7, for the cofactor `c`. -/
def Equation.Holds {G : Type} [AddCommGroup G] (e : Equation) (c : ℕ) (B R A : G) (S k : ℕ) : Prop :=
  match e with
  | .multiplied => c • S • B = c • R + c • k • A
  | .plain => S • B = R + k • A

section
variable {G : Type} [AddCommGroup G] {c l S S' k : ℕ} {B R A : G}

theorem Equation.multiplied_of_plain (h : plain.Holds c B R A S k) : multiplied.Holds c B R A S k := by
  simp only [Holds] at *; rw [h, nsmul_add]

/-- The multiplied equation is the plain one up to a point that the cofactor kills. -/
theorem Equation.multiplied_iff : multiplied.Holds c B R A S k ↔ ∃ T, c • T = 0 ∧ plain.Holds c B (R + T) A S k := by
  simp only [Holds]
  refine ⟨fun h => ⟨S • B - R - k • A, by rw [nsmul_sub, nsmul_sub, h]; abel, by abel⟩, ?_⟩
  rintro ⟨T, hT, h⟩
  rw [h, nsmul_add, nsmul_add, hT, add_zero]

theorem Equation.multiplied_iff_plain (co : c.Coprime l) (hB : l • B = 0) (hR : l • R = 0) (hA : l • A = 0) :
    multiplied.Holds c B R A S k ↔ plain.Holds c B R A S k := by
  refine ⟨fun h => ?_, multiplied_of_plain⟩
  simp only [Holds] at *
  have h1 : c • (S • B - (R + k • A)) = 0 := by rw [nsmul_sub, nsmul_add, h, sub_self]
  have h2 : l • (S • B - (R + k • A)) = 0 := by
    rw [nsmul_sub, nsmul_add, smul_comm l S, smul_comm l k, hB, hR, hA]; simp
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero] at h1 h2
  exact sub_eq_zero.1 (AddMonoid.addOrderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes co h1 h2))

theorem Equation.mod (h : (c * l) • A = 0) : multiplied.Holds c B R A S (k % l) ↔ multiplied.Holds c B R A S k := by
  have : c • k • A = c • (k % l) • A := by
    conv_lhs => rw [← Nat.div_add_mod k l, add_nsmul, nsmul_add, ← mul_nsmul', ← mul_assoc, mul_nsmul, h]
    simp
  simp only [Holds, this]

theorem Equation.S_unique {e : Equation} (co : c.Coprime l) (hB : addOrderOf B = l) (hS : S < l) (hS' : S' < l)
    (h : e.Holds c B R A S k) (h' : e.Holds c B R A S' k) : S = S' := by
  have m {S} (h : e.Holds c B R A S k) : multiplied.Holds c B R A S k := by
    cases e
    exacts [h, multiplied_of_plain h]
  have := (m h).trans (m h').symm
  rw [← mul_nsmul', ← mul_nsmul', nsmul_eq_nsmul_iff_modEq, hB] at this
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_left_of_coprime co.symm this) hS hS'

/-- The equations do not see a multiple of the order in `S`. -/
theorem Equation.add_mul {e : Equation} (hB : l • B = 0) (j : ℕ) :
    e.Holds c B R A (S + j * l) k ↔ e.Holds c B R A S k := by
  cases e <;> simp only [Holds, add_nsmul, mul_nsmul', hB, nsmul_zero, add_zero]

theorem Equation.holds_sign {e : Equation} {r s : ℕ} (hB : l • B = 0) :
    e.Holds c B ((r % l) • B) (s • B) ((r + k % l * s) % l) k := by
  have red (n : ℕ) : (n % l) • B = n • B := (nsmul_eq_mod_nsmul n hB).symm
  have : plain.Holds c B ((r % l) • B) (s • B) ((r + k % l * s) % l) k := by
    simp only [Holds]
    rw [red, red, add_nsmul, mul_nsmul, red, smul_comm s k]
  cases e
  exacts [multiplied_of_plain this, this]

end

/-! ## Octets -/

theorem natOfBytesLE_lt (X : Bytes) : natOfBytesLE X < 2 ^ (8 * X.length) := by
  induction X with
  | nil => simp [natOfBytesLE]
  | cons b X ih =>
    have := b.isLt
    change b.toNat + 256 * natOfBytesLE X < _
    rw [List.length_cons, Nat.mul_succ, pow_add]; omega

theorem natOfBytesLE_append (X Y : Bytes) :
    natOfBytesLE (X ++ Y) = natOfBytesLE X + 2 ^ (8 * X.length) * natOfBytesLE Y := by
  simp only [← natOfBitsLsb_bitsOfBytesLsb, ← length_bitsOfBytesLsb, ← natOfBitsLsb_append]
  simp [bitsOfBytesLsb]

theorem testBit_natOfBytesLE {n : ℕ} (X : Vector Byte n) (i : ℕ) :
    (natOfBytesLE X).testBit i = if h : i / 8 < n then X[i / 8].getLsbD (i % 8) else false := by
  rw [← natOfBitsLsb_bitsOfBytesLsb, testBit_natOfBitsLsb, getElem?_bitsOfBytesLsb]
  split <;> simp [*]

theorem natOfBytesLE_inj {n : ℕ} {X Y : Vector Byte n} (h : natOfBytesLE X = natOfBytesLE Y) : X = Y := by
  ext i hi j hj
  have := congrArg (·.testBit (8 * i + j)) h
  simpa [testBit_natOfBytesLE, show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega, hi, hj] using this

theorem nat_bytesLE {p : ℕ} (n : ℕ) (x : GF p) (h) : natOfBytesLE (x.bytesLE n h) = x.val := by
  simp [GF.bytesLE, natOfBytesLE_bytesLE]

/-- Setting the top bit of the last octet, where it is clear. -/
theorem nat_setTop {n : ℕ} (h : Vector Byte (n + 1)) (b : ℕ) (hb : b < 2) (hh : natOfBytesLE h < 2 ^ (8 * n + 7)) :
    natOfBytesLE (h.set n (h[n] ||| BitVec.ofNat 8 b <<< 7)) = natOfBytesLE h + 2 ^ (8 * n + 7) * b := by
  rw [add_comm (natOfBytesLE _), Nat.two_pow_add_eq_or_of_lt hh]
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [Nat.testBit_or, testBit_natOfBytesLE, Nat.testBit_two_pow_mul, Vector.getElem_set]
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  · split <;> simp; split <;> simp [*]
  · by_cases e : i = 8 * n + 7
    · subst e; simp [show (8 * n + 7) / 8 = n by omega, show (8 * n + 7) % 8 = 7 by omega]
    · have : (decide (i ≥ 8 * n + 7) && Nat.testBit 1 (i - (8 * n + 7))) = false := by
        rw [Bool.eq_false_iff]; simp [Nat.testBit_one_eq_true_iff_self_eq_zero]; omega
      rw [this]
      split
      · split
        next e' =>
          subst e'
          have : ∀ j < 7, (128#8).getLsbD j = false := by decide
          simp [this (i % 8) (by omega)]
        next => simp
      · simp

theorem halves {n : ℕ} (σ : Vector Byte (n + n)) {h h'} : first n σ.toList h ++ first n (σ.toList.drop n) h' = σ := by
  rw [← Vector.toList_inj]; simp [List.take_of_length_le]

theorem first_append {n : ℕ} (X Y : Vector Byte n) {h h'} :
    first n (X ++ Y).toList h = X ∧ first n ((X ++ Y).toList.drop n) h' = Y := by
  simp [← Vector.toList_inj, List.take_of_length_le]

/-! ## Points -/

variable {p : ℕ} [NeZero p]

theorem val_eq_zero {x : GF p} : x.val = 0 ↔ x = 0 :=
  ⟨fun h => GF.ext (h.trans (Nat.zero_mod p).symm), fun h => h ▸ Nat.zero_mod p⟩

variable [GF.OddPrime p]

theorem val_neg_mod_two {x : GF p} (hx : x ≠ 0) : (-x).val % 2 = 1 - x.val % 2 := by
  have := x.val_lt
  have := mt val_eq_zero.1 hx
  have := (GF.OddPrime.prime (p := p)).eq_two_or_odd.resolve_left (GF.OddPrime.two_lt (p := p)).ne'
  rw [GF.val_neg, Nat.mod_eq_of_lt (show p - x.val < p by omega)]; omega

theorem fermat {w : GF p} (hw : w ≠ 0) : w ^ (p - 1) = 1 := by
  have := FiniteField.pow_card_sub_one_eq_one w hw
  rwa [GF.card] at this

theorem sqrt_five (hp : p % 8 = 5) {a : GF p} (h : IsSquare a) :
    (a ^ ((p + 3) / 8)) ^ 2 = a ∨ (a ^ ((p + 3) / 8)) ^ 2 = -a := by
  obtain ⟨w, rfl⟩ := h
  rcases eq_or_ne w 0 with rfl | hw
  · simp [show (p + 3) / 8 ≠ 0 by omega]
  have := fermat hw
  rw [show p - 1 = (4 * (p / 8) + 2) * 2 by omega, pow_mul, sq_eq_one_iff] at this
  have e : ((w * w) ^ (p / 8 + 1)) ^ 2 = w * w * w ^ (4 * (p / 8) + 2) := by ring
  rw [show (p + 3) / 8 = p / 8 + 1 by omega, e]
  rcases this with h | h <;> simp [h]

theorem sqrt_three (hp : p % 4 = 3) {a : GF p} (h : IsSquare a) : (a ^ ((p + 1) / 4)) ^ 2 = a := by
  obtain ⟨w, rfl⟩ := h
  rcases eq_or_ne w 0 with rfl | hw
  · simp [show (p + 1) / 4 ≠ 0 by omega]
  have := fermat hw
  rw [show p - 1 = 4 * (p / 4) + 2 by omega] at this
  rw [show (p + 1) / 4 = p / 4 + 1 by omega]
  linear_combination w * w * this

theorem onCurve_iff {E : Edwards (GF p)} [E.Complete] {x y : GF p} :
    E.OnCurve (x, y) ↔ x ^ 2 = (1 - y ^ 2) / (E.a - E.d * y ^ 2) := by
  rw [eq_div_iff (Edwards.a_sub_ne y), Edwards.OnCurve]
  constructor <;> intro h <;> linear_combination h

/-- Decoding inverts encoding if `root y` finds an abscissa for `y` whenever there is one. -/
theorem decode_iff {E : Edwards (GF p)} [E.Complete] {k n x_0 : ℕ} (hp : p ≤ 2 ^ k) (h0 : x_0 < 2) (hn : n / 2 ^ k = x_0)
    (root : GF p → Option (GF p)) (sound : ∀ x y, root y = some x → E.OnCurve (x, y))
    (complete : ∀ x y, E.OnCurve (x, y) → (root y).isSome) (P : GF p × GF p) :
    ((GF.ofNat? p (n % 2 ^ k)).bind fun y => (root y).bind fun x =>
      if x = 0 ∧ x_0 = 1 then none else some (if x_0 ≠ x.val % 2 then -x else x, y)) = some P ↔
      E.OnCurve P ∧ P.2.val + 2 ^ k * (P.1.val % 2) = n := by
  obtain ⟨x', y'⟩ := P
  have z := val_eq_zero (p := p).2 rfl
  have lt := y'.val_lt
  have e : y'.val + 2 ^ k * (x'.val % 2) = n ↔ n % 2 ^ k = y'.val ∧ x'.val % 2 = x_0 := by
    constructor
    · rintro rfl
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by omega), zero_add] at hn
      exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)], hn⟩
    · rintro ⟨h1, h2⟩; rw [← h1, h2, ← hn, Nat.mod_add_div]
  simp only [Option.bind_eq_some_iff, GF.ofNat?_eq_some, e]
  constructor
  · rintro ⟨y, hy, x, hx, h⟩
    have c := sound _ _ hx
    split_ifs at h with h1 h2 <;> obtain ⟨rfl, rfl⟩ := h
    · have : x ≠ 0 := by rintro rfl; simp [z] at *; omega
      have := val_neg_mod_two this
      exact ⟨by simpa [Edwards.OnCurve] using c, hy, by omega⟩
    · exact ⟨c, hy, by omega⟩
  · rintro ⟨c, hy, rfl⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (complete _ _ c)
    refine ⟨y', hy, x, hx, ?_⟩
    obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 ((onCurve_iff.1 c).trans (onCurve_iff.1 (sound _ _ hx)).symm)
    · have : ¬(x' = 0 ∧ x'.val % 2 = 1) := by rintro ⟨rfl, h⟩; omega
      simp [this]
    · rcases eq_or_ne x 0 with rfl | h
      · simp [z]
      · have := val_neg_mod_two h
        simp [h, show (-x).val % 2 ≠ x.val % 2 by omega]

end Standards.Rfc8032
