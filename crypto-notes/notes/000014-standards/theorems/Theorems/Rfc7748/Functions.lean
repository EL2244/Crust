import Theorems.Rfc7748.Curves
import Standards.Rfc7748.Lemmas

/-! Sections 5 and 6: the encodings, the ladder and Diffie-Hellman. -/
namespace Standards.Rfc7748
open Montgomery
set_option exponentiation.threshold 448

/-! ## Encodings -/

private theorem testBit_bytes {n : ℕ} (b : Vector Byte n) (i : ℕ) :
    (natOfBytesLE b).testBit i = if h : i / 8 < n then b[i / 8].getLsbD (i % 8) else false := by
  rw [← natOfBitsLsb_bitsOfBytesLsb, testBit_natOfBitsLsb, getElem?_bitsOfBytesLsb]
  split_ifs with h <;> simp [h, Nat.mod_lt]

/-- Masking the most significant bit is reduction modulo `2^255`. -/
theorem mask_eq (u : Vector Byte 32) : natOfBytesLE (u.set 31 (u[31] &&& 0x7f)) = natOfBytesLE u % 2 ^ 255 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_mod_two_pow, testBit_bytes]
  by_cases h : i < 248
  · simp [show i / 8 < 32 by omega, Vector.getElem_set_ne, show 31 ≠ i / 8 by omega, show i < 255 by omega]
  by_cases h' : 256 ≤ i
  · simp [show ¬i / 8 < 32 by omega]
  obtain ⟨h, h'⟩ : 248 ≤ i ∧ i < 256 := by omega
  interval_cases i <;> simp

private theorem last_byte {n : ℕ} (b : Vector Byte (n + 1)) : b[n].toNat = natOfBytesLE b / 2 ^ (8 * n) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_div_two_pow, testBit_bytes, BitVec.testBit_toNat]
  split_ifs with h
  · congr 1 <;> [congr 1; skip] <;> omega
  · exact BitVec.getLsbD_of_ge _ _ (by omega)

private theorem minimal {n p : ℕ} [NeZero p] (hp : 2 ^ (8 * n) ≤ p) (u : GF p) (h) (w : Vector Byte (n + 1))
    (e : GF.ofNat p (natOfBytesLE w) = u) : w = u.bytesLE (n + 1) h ∨ (u.bytesLE (n + 1) h)[n] < w[n] := by
  replace e : natOfBytesLE w % p = natOfBytesLE (u.bytesLE (n + 1) h) := by rw [GF.natOfBytesLE_bytesLE, ← e]; rfl
  rcases lt_or_ge (natOfBytesLE w) p with lt | ge
  · exact .inl (Vector.toList_inj.1 (natOfBytesLE_injective (by simp) (by rwa [Nat.mod_eq_of_lt lt] at e)))
  · refine .inr (BitVec.lt_def.2 ?_)
    rw [last_byte, last_byte, Nat.lt_iff_add_one_le, ← Nat.add_div_right _ (Nat.two_pow_pos _), ← e]
    have := Nat.mod_le (natOfBytesLE w - p) p
    exact Nat.div_le_div_right (by rw [Nat.mod_eq_sub_mod ge]; omega)

/-- Of the arrays that are congruent to `u`, the encoding alone has the least last byte. -/
theorem bytesLE_minimal :
    (∀ (u : F25519) (w : Vector Byte 32), GF.ofNat _ (natOfBytesLE w) = u → w = u.bytesLE 32 ∨ (u.bytesLE 32)[31] < w[31]) ∧
    (∀ (u : F448) (w : Vector Byte 56), GF.ofNat _ (natOfBytesLE w) = u → w = u.bytesLE 56 ∨ (u.bytesLE 56)[55] < w[55]) :=
  ⟨fun u => minimal (by decide +kernel) u _, fun u => minimal (by decide +kernel) u _⟩

theorem decode_bytesLE25519 (u : F25519) : decodeUCoordinate25519 (u.bytesLE 32) = u := by
  rw [decodeUCoordinate25519, mask_eq, GF.natOfBytesLE_bytesLE, Nat.mod_eq_of_lt (u.val_lt.trans (by decide +kernel)),
    GF.ofNat_val]

theorem decode_bytesLE448 (u : F448) : decodeUCoordinate448 (u.bytesLE 56) = u := by
  rw [decodeUCoordinate448, GF.natOfBytesLE_bytesLE, GF.ofNat_val]

/-- `2^254` plus eight times a value below `2^251`, which is bits 3 to 253 of the string. -/
theorem decodeScalar25519_eq (k : Vector Byte 32) :
    decodeScalar25519 k = 2 ^ 254 + 8 * (natOfBytesLE k / 8 % 2 ^ 251) := by
  rw [show 8 * (natOfBytesLE k / 8 % 2 ^ 251) = (natOfBytesLE k >>> 3 % 2 ^ 251) <<< 3 by
      simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, mul_comm],
    ← mul_one (2 ^ 254), Nat.two_pow_add_eq_or_of_lt (by rw [Nat.shiftLeft_eq]; omega), mul_one]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [decodeScalar25519, Nat.testBit_or, Nat.testBit_two_pow,
    Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  rw [testBit_bytes (n := 32)]
  by_cases h : 8 ≤ i ∧ i < 248
  · rw [show 3 + (i - 3) = i by omega, testBit_bytes]
    simp [show i / 8 < 32 by omega, Vector.getElem_set_ne, show 31 ≠ i / 8 by omega, show 0 ≠ i / 8 by omega,
      show 254 ≠ i by omega, show 3 ≤ i by omega, show i - 3 < 251 by omega]
  by_cases h' : 256 ≤ i
  · simp [show ¬i / 8 < 32 by omega]; omega
  have : i < 8 ∨ 248 ≤ i ∧ i < 256 := by omega
  rcases this with h | ⟨h, h'⟩ <;> interval_cases i <;> simp [testBit_bytes]

/-- `2^447` plus four times a value below `2^445`, which is bits 2 to 446 of the string. -/
theorem decodeScalar448_eq (k : Vector Byte 56) :
    decodeScalar448 k = 2 ^ 447 + 4 * (natOfBytesLE k / 4 % 2 ^ 445) := by
  rw [show 4 * (natOfBytesLE k / 4 % 2 ^ 445) = (natOfBytesLE k >>> 2 % 2 ^ 445) <<< 2 by
      simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, mul_comm],
    ← mul_one (2 ^ 447), Nat.two_pow_add_eq_or_of_lt (by rw [Nat.shiftLeft_eq]; omega), mul_one]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [decodeScalar448, Nat.testBit_or, Nat.testBit_two_pow,
    Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  rw [testBit_bytes (n := 56)]
  by_cases h : 8 ≤ i ∧ i < 440
  · rw [show 2 + (i - 2) = i by omega, testBit_bytes]
    simp [show i / 8 < 56 by omega, Vector.getElem_set_ne, show 55 ≠ i / 8 by omega, show 0 ≠ i / 8 by omega,
      show 447 ≠ i by omega, show 2 ≤ i by omega, show i - 2 < 445 by omega]
  by_cases h' : 448 ≤ i
  · simp [show ¬i / 8 < 56 by omega]; omega
  have : i < 8 ∨ 440 ≤ i ∧ i < 448 := by omega
  rcases this with h | ⟨h, h'⟩ <;> interval_cases i <;> simp [testBit_bytes]

theorem a24_eq : a24_25519.val = (486662 - 2) / 4 ∧ a24_448.val = (156326 - 2) / 4 := by decide +kernel

/-! ## The ladder -/

section
variable {p bits : ℕ} [NeZero p] [GF.OddPrime p] {M : Montgomery (GF p)} [M.Smooth] {a24 : GF p}

private theorem ladder_point (hp : p ≤ 2 ^ bits) (ha : 4 * a24 = M.A - 2) (k : ℕ) (P : M.Point) :
    ladder bits a24 k (u₀ P.1) = u₀ ((k % 2 ^ bits) • P).1 := by
  rcases eq_or_ne (u₀ P.1) 0 with h | h
  · obtain ⟨a, b, e, e'⟩ := ladder_induction hp a24 0 k (fun _ a b => a.1 * a.2 = 0 ∧ b.1 * b.2 = 0) (by simp)
      (fun _ a b h => by simp only [double, sum]; grind) (fun _ a b h => by simp only [double, sum]; grind)
    have (m : ℕ) : u₀ (m • P).1 = 0 := by
      have hP : P + P = 0 := by
        obtain ⟨_ | ⟨u, v⟩, hP⟩ := P
        · rfl
        obtain rfl : u = 0 := h
        obtain rfl : v = 0 := by simpa [OnCurve, Smooth.B] using hP
        exact Subtype.ext (ite_eq_left ⟨rfl, neg_zero.symm⟩)
      rw [nsmul_eq_mod_nsmul m (two_nsmul P ▸ hP)]
      rcases Nat.mod_two_eq_zero_or_one m with e | e <;> simp [e, h]; rfl
    rw [h, e', this]
    rcases mul_eq_zero.1 e.1 with e | e <;> simp [e]
  obtain ⟨v, hv⟩ : ∃ v, P.1 = some (u₀ P.1, v) := by
    obtain ⟨_ | ⟨u, v⟩, _⟩ := P
    exacts [absurd rfl h, ⟨v, rfl⟩]
  have hv' : (-P).1 = some (u₀ P.1, -v) := by change neg P.1 = _; rw [hv]; rfl
  obtain ⟨a, b, e, e'⟩ := ladder_induction hp a24 (u₀ P.1) k
    (fun m a b => HasU a.1 a.2 (m • P).1 ∧ HasU b.1 b.2 ((m + 1) • P).1)
    (by rw [zero_nsmul, zero_add, one_nsmul, hv]; exact ⟨⟨one_ne_zero, rfl⟩, one_ne_zero, (mul_one _).symm⟩)
    (fun m a b e => ⟨by rw [two_mul, add_nsmul]; exact e.1.double ha, by
      rw [two_mul, add_assoc, add_nsmul]; exact e.1.add e.2 (by rw [succ_nsmul, add_sub_cancel_left]; exact hv) h⟩)
    (fun m a b e => ⟨by
      rw [show 2 * m + 1 = (m + 1) + m by ring, add_nsmul]
      exact e.2.add e.1 (by rw [succ_nsmul, sub_add_cancel_left, hv']) h, by
      rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by ring, add_nsmul]; exact e.2.double ha⟩)
  rw [e', e.1.div]

/-- The coordinate `u` of a point of Mathlib's curve `y² = x³ + A B x² + B² x`, which is
`B v² = u³ + A u² + u` with `x = B u`. It is 0 for the point at infinity. -/
def uCoordinate (M : Montgomery (GF p)) : M.toAffine.Point → GF p
  | .zero => 0
  | .some x _ _ => x / M.B

/-- The ladder computes the coordinate `u` of the multiple, for any `B`, so on the curve and on its twist. -/
theorem ladder_eq (hp : p ≤ 2 ^ bits) (ha : 4 * a24 = M.A - 2) {k : ℕ} (hk : k < 2 ^ bits) (P : M.toAffine.Point) :
    ladder bits a24 k (uCoordinate M P) = uCoordinate M (k • P) := by
  have e (P) : uCoordinate M P = u₀ (Point.equivAffine P).1 := by cases P <;> rfl
  rw [e, e, ladder_point hp ha, Nat.mod_eq_of_lt hk, map_nsmul]

/-- Every `u` belongs to a point of the curve or of its twist by a nonsquare `B`. -/
theorem exists_point {A B : GF p} (hA : A ^ 2 ≠ 4) (hB : ¬IsSquare B) (u : GF p) :
    ∃ M ∈ [(⟨A, 1⟩ : Montgomery (GF p)), ⟨A, B⟩], M.Smooth ∧ ∃ P : M.toAffine.Point, uCoordinate M P = u := by
  have B0 : B ≠ 0 := by rintro rfl; simp at hB
  by_cases h : IsSquare (u ^ 3 + A * u ^ 2 + u)
  · obtain ⟨v, hv⟩ := h
    have s : Smooth (⟨A, 1⟩ : Montgomery (GF p)) := ⟨GF.two_ne_zero', one_ne_zero, hA⟩
    exact ⟨_, by simp, s, .some _ _ ((nonsingular_iff _ u v).2 (show 1 * v ^ 2 = _ by rw [hv]; ring)),
      by simp [uCoordinate]⟩
  · obtain ⟨v, hv⟩ := GF.isSquare_mul h hB
    have s : Smooth (⟨A, B⟩ : Montgomery (GF p)) := ⟨GF.two_ne_zero', B0, hA⟩
    exact ⟨_, by simp, s, .some _ _ ((nonsingular_iff _ u (v / B)).2
      (show B * (v / B) ^ 2 = _ by field_simp; linear_combination -hv)), by simp [uCoordinate, B0]⟩

end

private theorem scalar_lt (a : Vector Byte 32) (b : Vector Byte 56) :
    decodeScalar25519 a < 2 ^ 255 ∧ decodeScalar448 b < 2 ^ 448 := by
  rw [decodeScalar25519_eq, decodeScalar448_eq]; omega

/-- X25519 multiplies the point of curve25519 (`B = 1`) or of a twist that has the decoded coordinate. -/
theorem X25519_eq {B : F25519} (hB : B ≠ 0) (k u : Vector Byte 32) (P : (Montgomery.mk curve25519.A B).toAffine.Point)
    (h : uCoordinate _ P = decodeUCoordinate25519 u) :
    X25519 k u = (uCoordinate _ (decodeScalar25519 k • P)).bytesLE 32 := by
  have : Smooth (Montgomery.mk curve25519.A B) := ⟨GF.two_ne_zero', hB, Smooth.A (M := curve25519)⟩
  rw [X25519, ← h, ladder_eq (M := ⟨_, B⟩) (by decide +kernel) (show _ = curve25519.A - 2 by decide +kernel)
    (scalar_lt k base448).1]

theorem X448_eq {B : F448} (hB : B ≠ 0) (k u : Vector Byte 56) (P : (Montgomery.mk curve448.A B).toAffine.Point)
    (h : uCoordinate _ P = decodeUCoordinate448 u) :
    X448 k u = (uCoordinate _ (decodeScalar448 k • P)).bytesLE 56 := by
  have : Smooth (Montgomery.mk curve448.A B) := ⟨GF.two_ne_zero', hB, Smooth.A (M := curve448)⟩
  rw [X448, ← h, ladder_eq (M := ⟨_, B⟩) (by decide +kernel) (show _ = curve448.A - 2 by decide +kernel)
    (scalar_lt base25519 k).2]

/-- Every input has such a point, with `B` equal to 1 or 2 for X25519 and to 1 or -1 for X448. -/
theorem exists_point25519 (u : F25519) :
    ∃ B ∈ [(1 : F25519), 2], ∃ P : (Montgomery.mk curve25519.A B).toAffine.Point, uCoordinate _ P = u := by
  obtain ⟨M, hM, _, h⟩ := exists_point (B := 2) (Smooth.A (M := curve25519)) (GF.not_isSquare (by decide +kernel)) u
  rcases List.mem_pair.1 hM with rfl | rfl <;> exact ⟨_, by simp, h⟩

theorem exists_point448 (u : F448) :
    ∃ B ∈ [(1 : F448), -1], ∃ P : (Montgomery.mk curve448.A B).toAffine.Point, uCoordinate _ P = u := by
  obtain ⟨M, hM, _, h⟩ := exists_point (B := -1) (Smooth.A (M := curve448)) (GF.not_isSquare (by decide +kernel)) u
  rcases List.mem_pair.1 hM with rfl | rfl <;> exact ⟨_, by simp, h⟩

/-- The unused bit of the output is zero. -/
theorem X25519_msb (k u : Vector Byte 32) : (X25519 k u)[31].msb = false := by
  have := testBit_bytes (X25519 k u) 255
  rw [X25519, GF.natOfBytesLE_bytesLE, Nat.testBit_lt_two_pow ((GF.val_lt _).trans (by decide +kernel))] at this
  exact this.symm

/-! ## Diffie-Hellman -/

theorem X25519_comm (a b u : Vector Byte 32) : X25519 a (X25519 b u) = X25519 b (X25519 a u) := by
  obtain ⟨B, hB, P, h⟩ := exists_point25519 (decodeUCoordinate25519 u)
  have hB : B ≠ 0 := by rcases List.mem_pair.1 hB with rfl | rfl <;> decide +kernel
  have e (a b) := X25519_eq hB a (X25519 b u) (decodeScalar25519 b • P)
    (by rw [X25519_eq hB b u P h, decode_bytesLE25519])
  rw [e, e, smul_comm]

theorem X448_comm (a b u : Vector Byte 56) : X448 a (X448 b u) = X448 b (X448 a u) := by
  obtain ⟨B, hB, P, h⟩ := exists_point448 (decodeUCoordinate448 u)
  have hB : B ≠ 0 := by rcases List.mem_pair.1 hB with rfl | rfl <;> decide +kernel
  have e (a b) := X448_eq hB a (X448 b u) (decodeScalar448 b • P)
    (by rw [X448_eq hB b u P h, decode_bytesLE448])
  rw [e, e, smul_comm]

theorem sharedSecret25519_comm (a b : Vector Byte 32) :
    sharedSecret25519 a (publicKey25519 b) = sharedSecret25519 b (publicKey25519 a) := by
  rw [sharedSecret25519, sharedSecret25519, publicKey25519, publicKey25519, X25519_comm]

theorem sharedSecret448_comm (a b : Vector Byte 56) :
    sharedSecret448 a (publicKey448 b) = sharedSecret448 b (publicKey448 a) := by
  rw [sharedSecret448, sharedSecret448, publicKey448, publicKey448, X448_comm]

theorem decode_base :
    decodeUCoordinate25519 base25519 = curve25519.P.1 ∧ decodeUCoordinate448 base448 = curve448.P.1 := by decide +kernel

theorem isAllZero_iff (K : Bytes) : isAllZero K ↔ ∀ b ∈ K, b = 0 := by
  have (a : Byte) : K.foldl (· ||| ·) a = 0 ↔ a = 0 ∧ ∀ b ∈ K, b = 0 := by
    induction K generalizing a <;> simp_all [and_assoc]
  simpa [isAllZero] using this 0

private theorem isAllZero_bytesLE {p n : ℕ} [NeZero p] (x : GF p) (h) : isAllZero (x.bytesLE n h) ↔ x = 0 := by
  have zero (K : Bytes) : (∀ b ∈ K, b = 0) ↔ natOfBytesLE K = 0 := by
    induction K <;> simp_all [natOfBytesLE, List.forall_mem_cons, -List.mem_cons, ← BitVec.toNat_inj]
  rw [isAllZero_iff, zero, GF.natOfBytesLE_bytesLE]
  exact ⟨fun e => GF.ext (e.trans (Nat.zero_mod p).symm), by rintro rfl; exact Nat.zero_mod p⟩

/-- In a group whose order divides `c l`, with `l` prime to `m` and `c` even, `c m P` has `u = 0` only if `c P = 0`. -/
private theorem uCoordinate_eq_zero {p : ℕ} [NeZero p] [GF.OddPrime p] {M : Montgomery (GF p)} [M.Smooth] {c l m : ℕ}
    (card : Nat.card M.Point ∣ 2 * c * l) (co : (2 * m).Coprime l) (P : M.toAffine.Point) :
    uCoordinate M ((2 * c * m) • P) = 0 ↔ (2 * c) • P = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [mul_nsmul, h, smul_zero]; rfl⟩
  have two : 2 • (2 * c * m) • P = 0 := by
    generalize (2 * c * m) • P = Q at h
    rcases Q with _ | ⟨x, y, e⟩
    · exact smul_zero _
    obtain rfl : x = 0 := by simpa [uCoordinate, Smooth.B] using h
    obtain rfl : y = 0 := by simpa [WeierstrassCurve.Affine.equation_iff, toAffine] using e.1
    rw [two_nsmul]; exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by simp [toAffine])
  rw [← mul_nsmul, mul_assoc, mul_comm m, ← addOrderOf_dvd_iff_nsmul_eq_zero] at two
  rw [← Nat.card_congr Point.equivAffine.toEquiv] at card
  have := Nat.dvd_gcd two ((addOrderOf_dvd_natCard P).trans card)
  rwa [Nat.gcd_mul_left, co, mul_one, addOrderOf_dvd_iff_nsmul_eq_zero] at this

/-- The check refuses exactly the points whose order divides the cofactor. -/
theorem sharedSecret25519_eq_none {B : F25519} (hB : B ≠ 0) (k u : Vector Byte 32)
    (P : (Montgomery.mk curve25519.A B).toAffine.Point) (h : uCoordinate _ P = decodeUCoordinate25519 u) :
    sharedSecret25519 k u = none ↔ curve25519.cofactor • P = 0 := by
  have : Smooth (Montgomery.mk curve25519.A B) := ⟨GF.two_ne_zero', hB, Smooth.A (M := curve25519)⟩
  obtain ⟨m, lt, e⟩ : ∃ m < 2 ^ 252, decodeScalar25519 k = 2 * 4 * m ∧ 0 < m :=
    ⟨2 ^ 251 + natOfBytesLE k / 8 % 2 ^ 251, by omega, by rw [decodeScalar25519_eq]; omega, by omega⟩
  have co {l : ℕ} (hl : l.Prime) (h : 2 ^ 252 < l) : (2 * m).Coprime l :=
    Nat.Coprime.mul_left ((Nat.coprime_of_lt_prime two_ne_zero (by omega) hl).symm)
      (Nat.coprime_of_lt_prime e.2.ne' (by omega) hl).symm
  rw [sharedSecret25519, ite_eq_left_iff, X25519_eq hB k u P h, isAllZero_bytesLE, imp_iff_not (by simp), not_not, e.1]
  rcases card25519 hB with c | c
  · exact uCoordinate_eq_zero c.dvd (co primes25519.2.1 (by decide +kernel)) P
  · exact uCoordinate_eq_zero (c ▸ Nat.mul_dvd_mul_right (by decide) _) (co primes25519.2.2 (by decide +kernel)) P

/-- The same holds for X448 but for one scalar, four times the order. -/
theorem sharedSecret448_eq_none {B : F448} (hB : B ≠ 0) (k u : Vector Byte 56)
    (P : (Montgomery.mk curve448.A B).toAffine.Point) (h : uCoordinate _ P = decodeUCoordinate448 u)
    (hk : decodeScalar448 k ≠ 4 * curve448.order) : sharedSecret448 k u = none ↔ curve448.cofactor • P = 0 := by
  have : Smooth (Montgomery.mk curve448.A B) := ⟨GF.two_ne_zero', hB, Smooth.A (M := curve448)⟩
  obtain ⟨m, lt, e⟩ : ∃ m < 2 ^ 446, decodeScalar448 k = 2 * 2 * m ∧ 0 < m :=
    ⟨2 ^ 445 + natOfBytesLE k / 4 % 2 ^ 445, by omega, by rw [decodeScalar448_eq]; omega, by omega⟩
  have co {l : ℕ} (hl : l.Prime) (h : 2 ^ 445 < l) (n : m ≠ l) : (2 * m).Coprime l :=
    Nat.Coprime.mul_left ((Nat.coprime_of_lt_prime two_ne_zero (by omega) hl).symm)
      ((Nat.Prime.coprime_iff_not_dvd hl).2 fun ⟨j, d⟩ => by
        obtain rfl | rfl | _ : j = 0 ∨ j = 1 ∨ 2 ≤ j := by omega
        exacts [by omega, by omega, by nlinarith]).symm
  rw [sharedSecret448, ite_eq_left_iff, X448_eq hB k u P h, isAllZero_bytesLE, imp_iff_not (by simp), not_not, e.1]
  rcases card448 hB with c | c
  · exact uCoordinate_eq_zero c.dvd (co primes448.2.1 (by decide +kernel) (by omega)) P
  · exact uCoordinate_eq_zero c.dvd (co primes448.2.2 (by decide +kernel) (lt.trans (by decide +kernel)).ne) P

/-- That scalar has an encoding, whose public key is the all-zero value. -/
theorem exists_publicKey448_zero : ∃ k, decodeScalar448 k = 4 * curve448.order ∧ isAllZero (publicKey448 k) :=
  ⟨bytesLE (.ofNat _ (4 * curve448.order)), by decide +kernel⟩

/-- Public keys whose points differ by one of small order give the same secrets. -/
theorem X25519_add_small {B : F25519} (hB : B ≠ 0) (k u u' : Vector Byte 32)
    (P T : (Montgomery.mk curve25519.A B).toAffine.Point) (h : uCoordinate _ P = decodeUCoordinate25519 u)
    (h' : uCoordinate _ (P + T) = decodeUCoordinate25519 u') (small : curve25519.cofactor • T = 0) :
    X25519 k u' = X25519 k u := by
  rw [X25519_eq hB k u P h, X25519_eq hB k u' _ h', nsmul_add, decodeScalar25519_eq,
    show 2 ^ 254 = 8 * 2 ^ 251 by norm_num, ← mul_add, mul_nsmul T, show 8 • T = 0 from small, smul_zero, add_zero]

theorem X448_add_small {B : F448} (hB : B ≠ 0) (k u u' : Vector Byte 56)
    (P T : (Montgomery.mk curve448.A B).toAffine.Point) (h : uCoordinate _ P = decodeUCoordinate448 u)
    (h' : uCoordinate _ (P + T) = decodeUCoordinate448 u') (small : curve448.cofactor • T = 0) :
    X448 k u' = X448 k u := by
  rw [X448_eq hB k u P h, X448_eq hB k u' _ h', nsmul_add, decodeScalar448_eq,
    show 2 ^ 447 = 4 * 2 ^ 445 by norm_num, ← mul_add, mul_nsmul T, show 4 • T = 0 from small, smul_zero, add_zero]

end Standards.Rfc7748
