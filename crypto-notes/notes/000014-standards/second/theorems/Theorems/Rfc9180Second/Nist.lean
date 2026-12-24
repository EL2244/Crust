import Standards.Rfc8439.Lemmas
import Standards.Sp80056a
import Theorems.Rfc9180Second.Scheme
import Theorems.Sp800186.Curves

/-! # RFC 9180, second text: P-256, P-384 and P-521 in 7.1, by the documents that it cites and in the group of points -/
namespace Standards.Rfc9180Second

theorem OS2IP_encode {m : ℕ} (a : GF m) : (OS2IP (encode a)).val = a.val := by rw [encode, OS2IP_I2OSP]

theorem decode_eq_ok {m : ℕ} {x} {a : GF m} : decode m x = .ok a ↔ x = encode a := by
  rw [decode, unless_eq_ok, GF.ofNat?_eq_some, ← OS2IP_encode, Fin.val_inj, OS2IP_injective.eq_iff]

/-- The conversion of SEC 1, 2.3.5, for a field whose elements have as many bytes there. -/
theorem encode_eq {m : ℕ} [NeZero m] (h : width m = Sec1.mlen (.prime m)) (a : GF m) :
    (encode a).toList = Sec1.elementToOctets (K := .prime m) a := by
  have := Sec1.octetsToInteger_injective (M := (encode a).cast h)
    ((OS2IP_encode a).trans (Sec1.octetsToInteger_elementToOctets (K := .prime m) a).symm)
  rw [← this]; rfl

abbrev orders : List ℕ := [Sp800186.P256.n, Sp800186.P384.n, Sp800186.P521.n]

theorem widths : ∀ m ∈ [Sp800186.P256.p, Sp800186.P384.p, Sp800186.P521.p] ++ orders, ∀ _ : NeZero m,
    width m = Sec1.mlen (.prime m) := fun m h _ =>
  (by decide +kernel : ∀ m ∈ _, width m = ceilDiv (Sec1.clog2 m) 8) m h

/-- The byte that keeps as many bits as the first byte of `m` has. -/
def bitmask (m : ℕ) : Byte := .ofNat 8 (2 ^ (m.log2 % 8 + 1) - 1)

theorem orders_eq : orders = [
      0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551,
      0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973,
      0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409] ∧
    orders.map bitmask = [0xFF, 0xFF, 0x01] := by decide +kernel

theorem OS2IP_mask {m : ℕ} (bytes : Vector Byte (width m)) :
    have : 0 < width m := Nat.succ_pos _
    (OS2IP (bytes.set 0 (bytes[0] &&& bitmask m))).val = (OS2IP bytes).val % 2 ^ (m.log2 + 1) := by
  obtain ⟨⟨_ | ⟨b, r⟩⟩, h⟩ := bytes
  · cases h
  have hr : r.length = m.log2 / 8 := by simpa [width] using h
  have lt : natOfBytesLE r.reverse < 2 ^ (8 * r.length) := by simpa [pow_eq] using natOfBytesLE_lt r.reverse
  have le : 2 ^ (m.log2 % 8 + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
  have : (b &&& bitmask m).toNat = b.toNat % 2 ^ (m.log2 % 8 + 1) := by
    rw [BitVec.toNat_and, bitmask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]
  have (b : Byte) : natOfBytesBE (b :: r) = natOfBytesLE r.reverse + 2 ^ (8 * r.length) * b.toNat := by
    rw [natOfBytesBE, List.reverse_cons, Rfc8439.natOfBytesLE_append, List.length_reverse]; rfl
  change natOfBytesBE ((b &&& bitmask m) :: r) = natOfBytesBE (b :: r) % _
  simp only [*]
  rw [show m.log2 + 1 = 8 * (m.log2 / 8) + (m.log2 % 8 + 1) by omega, pow_add 2 (8 * _),
    Nat.mod_mul (a := 2 ^ (8 * _)), ← hr,
    Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.mod_eq_of_lt lt, Nat.div_eq_of_lt lt,
    zero_add]

/-- A uniform candidate is refused with probability at most `2⁻³²`. -/
theorem refused : ∀ n ∈ orders,
    ((2 ^ (n.log2 + 1) - (n - 1)) / 2 ^ (n.log2 + 1) : ℚ) ≤ 1 / 2 ^ 32 := by decide +kernel

namespace Nist
variable {p : ℕ} [NeZero p] {D : Domain (.prime p)}

theorem OS2IP_serializeInteger (k : ℤ) : ((OS2IP (serializeInteger D k)).val : ℤ) = k % D.n :=
  (congrArg _ (OS2IP_encode _)).trans (coe_mod ..)

theorem validate_eq_ok {e P Q} : validate D e P = .ok Q ↔ D.OnCurve (some P) ∧ P = Q := by
  unfold validate; split <;> simp [*]

/-- Partial public-key validation, SP 800-56A, 5.6.2.3.4. -/
theorem partialValidation_eq_some {e Q P} :
    Sp80056a.ECC.partialValidation D Q = some P ↔ Q = some (P.1.val, P.2.val) ∧ validate D e P = .ok P := by
  rcases Q with _ | ⟨x, y⟩ <;>
    simp [Sp80056a.ECC.partialValidation, validate_eq_ok, Option.bind_eq_some_iff, Fq.ofNat?, GF.ofNat?_eq_some]
  grind

theorem PrivateKey.ext {a b : PrivateKey D} (h : a.d = b.d) : a = b := by
  obtain ⟨_, _, e⟩ := a; obtain ⟨_, _, e'⟩ := b
  cases h; cases e.symm.trans e'; rfl

theorem ofScalar_eq_some {d} {sk : PrivateKey D} : PrivateKey.ofScalar D d = some sk ↔ d = sk.d := by
  unfold PrivateKey.ofScalar; split
  · exact ⟨by rintro ⟨⟩; rfl, fun e => congrArg _ (PrivateKey.ext e)⟩
  · exact ⟨nofun, by rintro rfl; have := sk.eq; simp_all⟩

theorem DeserializePrivateKey_eq_ok {M sk} :
    (group D).DeserializePrivateKey M = .ok sk ↔ M = (group D).SerializePrivateKey sk := by
  simp [bind_eq_ok, decode_eq_ok, unless_eq_ok, ofScalar_eq_some]

theorem DeserializePublicKey_eq_ok {M P} : (group D).DeserializePublicKey M = .ok P ↔
    D.OnCurve (some P) ∧ M = (group D).SerializePublicKey P := by
  have parts {x y : Vector Byte (width p)} : M = #v[(0x04 : Byte)] ++ x ++ y ↔
      M[0] = 0x04 ∧ (.ofFn fun i => M[1 + i.val]) = x ∧ (.ofFn fun i => M[1 + width p + i.val]) = y := by
    refine ⟨by rintro rfl; refine ⟨?_, ?_, ?_⟩ <;> [skip; ext1; ext1] <;> simp [Vector.getElem_append]; grind, ?_⟩
    rintro ⟨h, rfl, rfl⟩
    ext1 i hi
    simp only [Vector.getElem_append, Vector.getElem_ofFn]
    split <;> [split; skip] <;> [(obtain rfl : i = 0 := by omega); (congr 1; omega); (congr 1; omega)]
    exact h
  simp only [parts]
  split <;> simp_all [bind_eq_ok, seq_eq_ok, map_eq_ok, decode_eq_ok, validate_eq_ok]
  grind

theorem SerializePublicKey_eq (h : width p = Sec1.mlen (.prime p)) (P) :
    ((group D).SerializePublicKey P).toList = Sec1.pointToOctets (K := .prime p) false (some P) := by
  simp only [Vector.toList_append, encode_eq h, Sec1.pointToOctets]; rfl

theorem candidate_eq_some {bytes sk} :
    candidate D bytes = some sk ↔ (OS2IP bytes).val % 2 ^ (D.n.log2 + 1) = sk.d.val := by
  simp [candidate, Option.bind_eq_some_iff, GF.ofNat?_eq_some, ofScalar_eq_some]

/-- The first counter whose candidate is a key decides. -/
theorem sample_eq_ok (f : Bytes → Bytes → Vector Byte (width D.n)) (sk) :
    (group D).sample (fun label info => .ok (f label info)) = .ok sk ↔ ∃ c : Fin (256 ^ 1),
      candidate D (f "candidate" (I2OSP 1 c)) = some sk ∧ ∀ c' < c, candidate D (f "candidate" (I2OSP 1 c')) = none := by
  simp only [ok_eq_pure (f _ _), map_pure, List.findSomeM?_pure, pure_bind, unless_eq_ok,
    ← Fin.findSome?_eq_findSome?_finRange, Fin.findSome?_eq_some_iff]

theorem sample_eq_error (f : Bytes → Bytes → Vector Byte (width D.n)) (e) :
    (group D).sample (fun label info => .ok (f label info)) = .error e ↔
      e = .DeriveKeyPairError ∧ ∀ c : Fin (256 ^ 1), candidate D (f "candidate" (I2OSP 1 c)) = none := by
  simp only [ok_eq_pure, map_pure, List.findSomeM?_pure, pure_bind, ← Fin.findSome?_eq_findSome?_finRange,
    ← Fin.findSome?_eq_none_iff]
  cases Fin.findSome? _ <;> simp [Error.unless, eq_comm]

variable [GF.OddPrime p]

/-- The uncompressed conversion of SEC 1, 2.3.4. -/
theorem octetsToPoint_eq (h : width p = Sec1.mlen (.prime p)) (M : Vector Byte (group D).Npk) (P) :
    Sec1.octetsToPoint D.toCurve M = some (some P) ↔ (group D).DeserializePublicKey M = .ok P := by
  have := Sec1.mlen_pos (K := .prime p)
  have len := @Sec1.length_pointToOctets (.prime p) true
  rw [Sec1.octetsToPoint_eq_some_iff, DeserializePublicKey_eq_ok, ← SerializePublicKey_eq h, Vector.toList_inj]
  refine and_congr_right fun _ => ⟨?_, (.inr <| .inl ·)⟩
  rintro (e | e | ⟨_, _, -, -, e | e⟩) <;>
    first | exact e | (have := congrArg List.length e; simp [len, h] at this; omega)

variable [D.Valid]

theorem mul_G (k : ℕ) : D.mul k D.G = (k • D.base).1 := (Curve.Point.val_nsmul k D.base).symm

/-- The scalars that hold a public key are those other than zero. -/
theorem ofScalar_eq_none {d} : PrivateKey.ofScalar D d = none ↔ d = 0 := by
  have : D.mul d.val D.G = none ↔ d = 0 := by
    rw [mul_G, Curve.Point.val_eq_none, D.nsmul_base_eq_zero_iff]
    exact ⟨fun h => GF.ext (Nat.eq_zero_of_dvd_of_lt h d.val_lt), by rintro rfl; exact Dvd.intro 0 rfl⟩
  unfold PrivateKey.ofScalar; split <;> simp_all

theorem candidate_eq_none {bytes} : candidate D bytes = none ↔
    (OS2IP bytes).val % 2 ^ (D.n.log2 + 1) = 0 ∨ (OS2IP bytes).val % 2 ^ (D.n.log2 + 1) ≥ D.n := by
  simp only [candidate, GF.ofNat?]
  split
  · exact (ofScalar_eq_none (D := D)).trans (Fin.ext_iff.trans ⟨.inl, (·.resolve_right (by omega))⟩)
  · simp; omega

/-- The public key as an element of the group, which is Mathlib's. -/
noncomputable def PrivateKey.point (sk : PrivateKey D) : D.Point := sk.d.val • D.base

theorem val_point (sk : PrivateKey D) : sk.point.1 = some sk.Q := (mul_G _).symm.trans sk.eq

theorem DH_eq_ok {sk P z} : (group D).DH sk P = .ok z ↔
    ∃ h, ∃ Q, (sk.d.val • (⟨some P, h⟩ : D.Point)).1 = some Q ∧ encode Q.1 = z := by
  simp only [bind_eq_ok, map_eq_ok, validate_eq_ok, unless_eq_ok]
  exact ⟨fun ⟨_, ⟨h, e⟩, Q, e', z⟩ => ⟨h, Q, (Curve.Point.val_nsmul ..).trans (e ▸ e'), z⟩,
    fun ⟨h, Q, e, z⟩ => ⟨_, ⟨h, rfl⟩, Q, (Curve.Point.val_nsmul _ ⟨_, h⟩).symm.trans e, z⟩⟩

/-- On a curve of prime order the exchange fails for invalid public keys only. -/
theorem DH_ok (h : D.h = 1) (sk P) : ((group D).DH sk P).toBool ↔ D.OnCurve (some P) := by
  refine ⟨fun e => by_contra fun n => by simp [validate, n, bind, Except.bind, Except.toBool] at e, fun on => ?_⟩
  have ne : sk.d.val • (⟨some P, on⟩ : D.Point) ≠ 0 := fun e => by
    have card : addOrderOf (⟨some P, on⟩ : D.Point) ∣ D.n := 
      (addOrderOf_dvd_natCard _).trans (Domain.Valid.card.trans (by rw [h, one_mul])).dvd
    rcases (Nat.dvd_prime (Domain.Valid.prime (D := D))).1 card with one | n
    · cases Curve.Point.val_eq_none.2 (AddMonoid.addOrderOf_eq_one_iff.1 one)
    · have := Nat.eq_zero_of_dvd_of_lt (n.symm.dvd.trans (addOrderOf_dvd_iff_nsmul_eq_zero.2 e)) sk.d.val_lt
      have := val_point sk
      simp_all [PrivateKey.point, Curve.Point.val_zero]
  obtain ⟨Q, e⟩ := Option.ne_none_iff_exists'.1 (mt Curve.Point.val_eq_none.1 ne)
  rw [DH_eq_ok.2 ⟨on, Q, e, rfl⟩]; rfl

theorem correct : (group D).Correct where
  DH_comm a b := by
    have on (a : PrivateKey D) : D.OnCurve (some a.Q) := val_point a ▸ a.point.2
    have mul (a b : PrivateKey D) : D.mul a.d.val (some b.Q) = (a.d.val • b.point).1 := by
      rw [Curve.Point.val_nsmul, val_point]
    simp only [validate, on, ite_true, ok_eq_pure, pure_bind, mul, PrivateKey.point, smul_comm a.d.val]
  roundtrip a := DeserializePublicKey_eq_ok.2 ⟨val_point a ▸ a.point.2, rfl⟩

end Nist

end Standards.Rfc9180Second
