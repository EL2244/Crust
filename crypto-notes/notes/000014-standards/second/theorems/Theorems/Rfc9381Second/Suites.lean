import Theorems.Rfc9381Second.Mathematics
import Standards.Rfc6979.Lemmas
import Theorems.Rfc7748.Functions
import Theorems.Rfc8032.Ed25519
import Theorems.Rfc9380.Suites
import Theorems.Sec1.Conversions
import Theorems.Sp800186.Curves

/-! The groups of the four ECVRF ciphersuites. -/
namespace Standards.Rfc9381Second.Mathematics.EC
open Rfc9381Second.EC

/-- 5.4.1.2. -/
theorem DST_eq {E : Type} (O : Options E) (ID : Bytes) : O.DST ID = Rfc8032.ascii "ECVRF_" ++ ID ++ O.id := by
  rw [Options.DST]; congr 2

open Rfc6979 in
/-- 5.4.2.1: the nonce is the first candidate in the range. -/
theorem nonce6979_iff {E : Type} (O : Options E) {x m h k} : O.nonce6979 x m h = some k ↔
    have := O.sizes; have := m.2
    let s := seed O.Hash (int2octets O.q x (by have := x.2; omega) ++
      bits2octets O.q (bitsOfBytesMsb (O.Hash m (by omega))))
    let T (n : ℕ) := candidate O.Hash O.q (later O.Hash O.q (by omega) s n)
    ∃ n, IsLeast {n | T n ∈ Set.Ico 1 O.q} n ∧ T n = k := by
  have := NeZero.pos O.q
  simp only [Options.nonce6979, kOfHash, generate, Option.map_eq_some_iff, search_eq_some, Subtype.exists,
    IsLeast, lowerBounds, Set.mem_ofPred_eq, Set.mem_Ico, exists_prop, and_true, true_and, Prod.mk.eta]
  constructor
  · rintro ⟨_, _, ⟨n, rfl, miss⟩, rfl⟩
    exact ⟨n, ⟨by omega, fun j _ => not_lt.1 fun lt => miss j lt (by omega)⟩, rfl⟩
  · rintro ⟨n, ⟨_, least⟩, e⟩
    exact ⟨k, by omega, ⟨n, e, fun j lt _ => (least (a := j) (by omega)).not_gt lt⟩, rfl⟩

/-- 5.4.1.2: the point is that of the map for some field element, times `h_eff`. -/
theorem h2cSuite_eq {E : Type} (O : Options E) {p : ℕ} [NeZero p] {T : Rfc9380.Suite (GF p) E}
    (e : T.encoding = .encode_to_curve) {salt alpha H} (h : O.h2cSuite T salt alpha = .ok H) :
    ∃ u, T.E.mul T.h_eff (T.f u) = H := by
  simp only [Options.h2cSuite, orElse_eq_ok, Rfc9380.Suite.encode, e, Rfc9380.encode_to_curve, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, h⟩ := h
  exact ⟨_, h⟩

namespace P256
open Sp800186 (P256)

/-- 5.5. -/
theorem lengths : size P256.n = 32 ∧ Sec1.mlen (.prime Sp800186.P256.p) = 32 := by decide +kernel

noncomputable def model (id : Byte) : Model (EC.P256.options id) P256.Point where
  ι := Subtype.val
  injective := Subtype.val_injective
  zero := Curve.Point.val_zero
  sub := Curve.Point.val_sub
  smul := Curve.Point.val_nsmul
  B := P256.base
  base := rfl
  prime := Domain.Valid.prime
  order := P256.addOrderOf_base
  card := Domain.Valid.card
  decode e := ⟨⟨_, Sec1.octetsToPoint_onCurve _ e⟩, rfl⟩
  decode_encode P := Sec1.octetsToPoint_pointToOctets _ _ P.2

/-- 5.4.5: only the point at infinity is invalid. -/
theorem weak_iff (id : Byte) (Y : P256.Point) : (EC.P256.options id).Weak Y.1 ↔ Y = 0 :=
  (EC.weak_iff (model id) Y).trans (by simp)

private theorem sound {id f} (h : ∀ {salt alpha H}, f salt alpha = .ok H → ∃ H' : P256.Point, H'.1 = H ∧ H' ≠ 0) :
    Sound (S := EC.P256.suite id f) (model id) := by
  have small (x : Sec1.Interval P256.n) : ¬P256.n ∣ x := Nat.not_dvd_of_pos_of_lt x.2.1 (by have := x.2; omega)
  refine ⟨fun x => by simpa using small x, fun e => ?_⟩
  obtain ⟨H, rfl, ne⟩ := h e
  have order : P256.n • H = 0 := by rw [← one_mul P256.n, ← (model id).card, card_nsmul_eq_zero']
  refine ⟨H, rfl, order, fun x => (Sec1.length_pointToOctets ..).trans ?_⟩
  refine (if_no (mt Curve.Point.val_eq_none.1 fun e => small x ?_) ..).trans (congrArg (· + 1) lengths.2)
  have := Fact.mk (model id).prime
  exact (addOrderOf_eq_prime order ne).symm.dvd.trans (addOrderOf_dvd_iff_nsmul_eq_zero.2 e)

theorem sound_TAI : Sound (S := EC.P256.TAI) (model _) := sound fun e => by
  obtain ⟨H, rfl, order⟩ := order_tryAndIncrement (model 1) (fun s _ => (model 1).decode (s := 2 :: s)) e
  exact ⟨H, rfl, fun e => (model 1).prime.ne_one (by rw [← order, e, addOrderOf_zero])⟩

theorem sound_SSWU : Sound (S := EC.P256.SSWU) (model _) := sound fun {_ _ H} e => by
  have on := (Rfc9380.P256.lands _ (List.mem_pair.2 (.inr rfl)) _ _ _ (orElse_eq_ok.1 e)).1
  rw [Rfc9380.curves_eq.1] at on
  refine ⟨⟨H, on⟩, rfl, mt Curve.Point.val_eq_none.2 fun (zero : H = none) => ?_⟩
  obtain ⟨u, e⟩ := h2cSuite_eq _ rfl e
  rw [zero] at e
  cases (iterate.eq_def _ _ _ 1).symm.trans e |>.symm.trans
    (congrArg (fun Q => Weierstrass.add _ (Weierstrass.add _ Q Q) _) (iterate.eq_def _ _ _ 0))

end P256

namespace Edwards25519
open Rfc7748 Rfc8032 Rfc9381Second.EC.Edwards25519

attribute [local irreducible] Ed25519.encode Ed25519.decode Ed25519.secretScalar

/-- 5.5. -/
theorem lengths : size Ed25519.L = 32 := by decide +kernel

theorem decode_iff {s : Bytes} {P : F25519 × F25519} :
    decode s = some P ↔ edwards25519.OnCurve P ∧ s = Ed25519.encode P := by
  refine Option.dite_none_right_eq_some.trans ?_
  simp only [Ed25519.decode_eq_some, ← Vector.toList_inj, toList_first]
  exact ⟨fun ⟨h, c, e⟩ => ⟨c, by rw [e, List.take_of_length_le h.le]⟩, by rintro ⟨c, rfl⟩; simp [c]⟩

noncomputable def model (id : Byte) : Model (options id) edwards25519.Point where
  ι := Subtype.val
  injective := Subtype.val_injective
  zero := rfl
  sub := Edwards.Point.val_sub
  smul := Edwards.Point.val_nsmul
  B := edwards25519.base
  base := rfl
  prime := primes25519.2.1
  order := order_edwards25519.1
  card := order_edwards25519.2
  decode {_ P} e := ⟨⟨P, (decode_iff.1 e).1⟩, rfl⟩
  decode_encode P := decode_iff.2 ⟨P.2, rfl⟩

private theorem scalar (SK) (d : Ed25519.L ∣ 8 * Ed25519.secretScalar SK) : False := by
  have e : Ed25519.secretScalar SK = decodeScalar25519 (first 32 (Ed25519.SHA512 SK (by bound)).toList) := by
    simp only [Ed25519.secretScalar, decodeScalar25519, Id.run_pure]
  rw [e, decodeScalar25519_eq, show 2 ^ 254 = 8 * 2 ^ 251 from rfl, ← mul_add, ← mul_assoc] at d
  have := Nat.le_of_dvd (by omega) ((show Ed25519.L.Coprime (8 * 8) by decide +kernel).dvd_of_dvd_mul_left d)
  have : 2 ^ 252 < Ed25519.L := by decide +kernel
  omega

private theorem sound {id f} (h : ∀ {salt alpha H}, f salt alpha = .ok H →
    ∃ H' : edwards25519.Point, H'.1 = H ∧ Ed25519.L • H' = 0) : Sound (S := suite id f) (model id) :=
  ⟨scalar, fun e => let ⟨H, e, order⟩ := h e; ⟨H, e, order, fun _ => Vector.length_toList ..⟩⟩

theorem sound_TAI : Sound (S := TAI) (model _) := sound fun e => by
  obtain ⟨H, rfl, order⟩ := order_tryAndIncrement (model 3) (fun s _ => (model 3).decode (s := first 32 s.toList)) e
  exact ⟨H, rfl, addOrderOf_dvd_iff_nsmul_eq_zero.1 order.dvd⟩

theorem sound_ELL2 : Sound (S := ELL2) (model _) := sound fun {_ _ H} e => by
  have lands := Rfc9380.edwards25519.lands _ (List.mem_pair.2 (.inr rfl)) _ _ _ (orElse_eq_ok.1 e)
  change _ ∧ Rfc9380.edwards25519.E.mul _ _ = _ at lands
  rw [Rfc9380.curves_eq.2.2.2.2.2.1] at lands
  exact ⟨⟨H, lands.1⟩, rfl, Subtype.ext ((Edwards.Point.val_nsmul ..).trans lands.2)⟩

/-- The roots of `d z² + 2 z - 1`, one of which is `bad_y2 ^ 2`. -/
private theorem quartic : ∃ r, edwards25519.d * (.ofNat _ bad_y2 ^ 2 + r) = -2 ∧
    edwards25519.d * (.ofNat _ bad_y2 ^ 2 * r) = -1 ∧ ¬IsSquare r :=
  ⟨-2 / edwards25519.d - .ofNat _ bad_y2 ^ 2, by decide +kernel, by decide +kernel, GF.not_isSquare (by decide +kernel)⟩

/-- 5.4.5: the points whose order divides 8, by their second coordinate. -/
theorem small_iff (P : edwards25519.Point) :
    8 • P = 0 ↔ P.1.2 ∈ [0, 1, .ofNat _ bad_y2, -.ofNat _ bad_y2, -1] := by
  obtain ⟨⟨x, y⟩, h⟩ := P
  have den := Edwards.den_ne h h
  rw [show 8 = 2 * 4 from rfl, mul_nsmul, Edwards.Point.four_nsmul_eq_zero, two_nsmul, Edwards.Point.val_add]
  simp only [Edwards.add, mul_eq_zero, div_eq_zero_iff, den.1, den.2, or_false, List.mem_cons, List.not_mem_nil]
  have x0 := Edwards.x_eq_zero h
  have unit := Edwards.a_sub_ne (E := edwards25519) y
  obtain ⟨r, sum, product, nonsquare⟩ := quartic
  generalize GF.ofNat p25519 bad_y2 = b at *
  have d := Edwards.d_ne (E := edwards25519)
  have two := GF.two_ne_zero' (p := p25519)
  have ne : y ^ 2 ≠ r := fun e => nonsquare ⟨y, by rw [← e, sq]⟩
  have key : (edwards25519.a - edwards25519.d * y ^ 2) * (y * y - edwards25519.a * x * x) =
      -edwards25519.d * ((y ^ 2 - b ^ 2) * (y ^ 2 - r)) := by
    have a : edwards25519.a = -1 := rfl
    rw [Edwards.OnCurve, a] at h
    rw [a]; linear_combination h - y ^ 2 * sum + product
  have eight : y * y - edwards25519.a * x * x = 0 ↔ y = b ∨ y = -b := by
    rw [← mul_eq_zero_iff_left unit, key, mul_eq_zero_iff_left (neg_ne_zero.2 d),
      mul_eq_zero_iff_right (sub_ne_zero.2 ne), sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  have four : x * y + x * y = 0 ↔ x = 0 ∨ y = 0 := by rw [← two_mul]; simp [two]
  rw [eight, four, x0]
  change ((y = 1 ∨ y = -1) ∨ y = 0) ∨ y = b ∨ y = -b ↔ y = 0 ∨ y = 1 ∨ y = b ∨ y = -b ∨ y = -1
  exact iff_of_eq (by ac_rfl)

/-- 5.4.5: the two algorithms agree, also on a string whose number is not reduced. -/
theorem listed_iff (id : Byte) {y : Vector Byte 32} {P : edwards25519.Point}
    (h : P.1.2 = .ofNat _ ((Endian.little.number y).val % 2 ^ 255)) : Listed y ↔ (options id).Weak P.1 := by
  refine .trans ?_ (EC.weak_iff (model id) P).symm
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, small_iff, h, Listed]
  have := Nat.mod_lt (Endian.little.number y).val (Nat.two_pow_pos 255)
  generalize _ % 2 ^ 255 = n at *
  have values : ([0, 1, .ofNat _ bad_y2, -.ofNat _ bad_y2, -1] : List F25519).map GF.val =
      [0, 1, bad_y2, p25519 - bad_y2, p25519 - 1] := by decide +kernel
  rw [← List.mem_map_of_injective (f := GF.val) fun _ _ => GF.ext, values, GF.val_ofNat]
  simp only [List.mem_cons, List.not_mem_nil, or_false, p25519, bad_y2]
  constructor <;> intro <;> omega

end Edwards25519
end Standards.Rfc9381Second.Mathematics.EC
