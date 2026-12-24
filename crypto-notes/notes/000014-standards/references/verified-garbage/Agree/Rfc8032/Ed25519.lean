import Agree.Fips180
import Agree.Rfc8032.Common
import Theorems.Rfc8032.Illustration
import VerifiedGarbage.Spec.Ed25519

/-! RFC 8032, sections 5.1 and 6. The outside file has the scheme Ed25519 only, and its functions take lists. -/
namespace Agree.Rfc8032
open Standards Standards.Rfc7748 Standards.Rfc8032 Standards.Rfc8032.Ed25519
open VG hiding Byte
open Edwards (Represents)

/-- Their points are our extended coordinates. -/
def extended (P : Spec.Ed25519.Point) : Extended F := ⟨P.X, P.Y, P.Z, P.T⟩

private theorem pow : Spec.X25519.pow = fun (a : F) (e : ℕ) => a ^ e := funext₂ Rfc7748.x25519_pow

theorem ed25519_L : Spec.Ed25519.L = L := by decide +kernel
theorem ed25519_d : Spec.Ed25519.d = d := by
  rw [Spec.Ed25519.d, pow]; exact show (0 - 121665 : F) * 121666 ^ (p - 2) = d by decide +kernel
theorem ed25519_sqrtM1 : Spec.Ed25519.sqrtM1 = (2 ^ ((p - 1) / 4) : F) := Rfc7748.x25519_pow ..
theorem ed25519_identity : extended Spec.Ed25519.identity = .ofAffine (0, 1) := by decide +kernel
theorem ed25519_basePoint : extended Spec.Ed25519.basePoint = .ofAffine B := by decide +kernel

theorem ed25519_decodeLE (b : Bytes) : Spec.Ed25519.decodeLE b = natOfBytesLE b := by
  induction b with
  | nil => rfl
  | cons a b ih => rw [Spec.Ed25519.decodeLE, ih]; rfl

theorem ed25519_encodeLE (n x : ℕ) : Spec.Ed25519.encodeLE n x = (bytesLE (.ofNat (8 * n) x)).toList :=
  Curve.low_bytes n x

private theorem scalar (n x : ℕ) (h) :
    Spec.Ed25519.encodeLE n (x % Spec.Ed25519.L) = ((GF.ofNat L x).bytesLE n h).toList := by
  rw [ed25519_L]; exact Rfc7748.encode (.ofNat L x) n h

/-- All coordinates, on the curve or not. -/
theorem ed25519_pointAdd (P Q : Spec.Ed25519.Point) :
    extended (Spec.Ed25519.pointAdd P Q) = add (extended P) (extended Q) := by
  unfold Spec.Ed25519.pointAdd; rw [ed25519_d]; rfl

private theorem represents_mul (s : ℕ) {r} {P : edwards25519.Point} (h : Represents (extended r) P) :
    Represents (extended (Spec.Ed25519.pointMul s r)) (s • P) :=
  double_add (fun r P => Represents (extended r) P) (fun _ _ => Spec.Ed25519.pointMul.eq_def ..)
    (ed25519_identity ▸ .ofAffine 0) (fun h h' => ed25519_pointAdd .. ▸ represents_add h h') s h

/-- All scalars, and all coordinates of points on the curve. -/
theorem ed25519_pointMul (s : ℕ) {r} {P : edwards25519.Point} (h : Represents (extended r) P) :
    (extended (Spec.Ed25519.pointMul s r)).toAffine = mul s P.1 := by
  rw [(represents_mul s h).toAffine, mul_eq]

private theorem base : Represents (extended Spec.Ed25519.basePoint) edwards25519.base :=
  ed25519_basePoint ▸ .ofAffine edwards25519.base

/-- All coordinates with `Z ≠ 0`. -/
theorem ed25519_pointEqual {P Q : Spec.Ed25519.Point} (hP : (extended P).z ≠ 0) (hQ : (extended Q).z ≠ 0) :
    Spec.Ed25519.pointEqual P Q ↔ (extended P).toAffine = (extended Q).toAffine := by
  rw [Spec.Ed25519.pointEqual, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]; exact cross hP hQ

/-- All coordinates. -/
theorem ed25519_encodePoint (P : Spec.Ed25519.Point) :
    Spec.Ed25519.encodePoint P = (encode (extended P).toAffine).toList := by
  rw [← low_bytes_nat, Extended.toAffine, nat_encode, mul_comm, Spec.Ed25519.encodePoint, pow]; rfl

private theorem bind_sign (x y : F) (b : Bool) :
    (some x >>= fun x => if decide (x = 0) && b then none else some (if (x.val % 2 == 1) == b then x else 0 - x)).map
      (·, y) = (some x).bind fun x =>
        if x = 0 ∧ b.toNat = 1 then none else some (if b.toNat ≠ x.val % 2 then -x else x, y) := choose_sign x y b

private theorem recoverX (y : F) (b : Bool) {u v x : F} (hu : u = y ^ 2 - 1) (hv : v = d * y ^ 2 + 1)
    (hx : x = u * v ^ 3 * (u * v ^ 7) ^ ((p - 5) / 8)) : (Spec.Ed25519.recoverX y b).map (β := F × F) (·, y) =
    (if v * x ^ 2 = u then some x else if v * x ^ 2 = -u then some (x * 2 ^ ((p - 1) / 4)) else none).bind fun x =>
      if x = 0 ∧ b.toNat = 1 then none else some (if b.toNat ≠ x.val % 2 then -x else x, y) := by
  let f (x : F) := if decide (x = 0) && b then none else some (if (x.val % 2 == 1) == b then x else 0 - x)
  have : Spec.Ed25519.recoverX y b =
      if v * x * x = u then some x >>= f
      else if v * x * x = 0 - u then some (x * 2 ^ ((p - 1) / 4)) >>= f else none >>= f := by
    rw [sq] at hu; rw [sq, ← mul_assoc] at hv; subst hu hv hx
    unfold Spec.Ed25519.recoverX
    rw [ed25519_sqrtM1, pow, ed25519_d]; rfl
  rw [this, sq x, ← mul_assoc, zero_sub]
  split_ifs
  exacts [bind_sign .., bind_sign .., rfl]

/-- All strings of 32 bytes. -/
theorem ed25519_decodePoint (s : Vector Byte 32) :
    (Spec.Ed25519.decodePoint s.toList).map extended = (decode s).map .ofAffine := by
  have := top_bit (k := 255) (by simpa using natOfBytesLE_lt s)
  simp only [Spec.Ed25519.decodePoint, decode, ed25519_decodeLE, this, GF.ofNat?]
  rw [if_no (by simp)]
  by_cases h : natOfBytesLE s % 2 ^ 255 < p
  · have := congrArg (Option.map Extended.ofAffine) (recoverX ⟨_, h⟩ ((natOfBytesLE s).testBit 255) rfl rfl rfl)
    rw [dif_yes h, dif_yes (c := _ < Spec.X25519.P) h]
    refine .trans (.trans ?_ this) (congrArg _ ?_)
    · change _ = Option.map _ (Option.map _ (Spec.Ed25519.recoverX ⟨_, h⟩ _))
      erw [Option.map_map, Option.bind_eq_bind, Option.map_bind]; exact (Option.map_eq_bind ..).symm
    · refine .trans ?_ (Option.bind_some ..).symm
      split_ifs <;> rfl
  · rw [dif_no h, dif_no (c := _ < Spec.X25519.P) h]; rfl

theorem ed25519_decodePoint_length {s : Bytes} (h : s.length ≠ 32) : Spec.Ed25519.decodePoint s = none := by
  simp [Spec.Ed25519.decodePoint, h]

private theorem prune (b : Vector Byte 32) : (natOfBytesLE b &&& (2 ^ 254 - 8)) ||| 2 ^ 254 = natOfBytesLE
    (let b := b.set 0 (b[0] &&& 0xF8); let b := b.set 31 (b[31] &&& 0x7F); b.set 31 (b[31] ||| 0x40)) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  obtain ⟨j, k, hk, rfl⟩ : ∃ j k, k < 8 ∧ i = 8 * j + k := ⟨i / 8, i % 8, by omega⟩
  rw [show 2 ^ 254 - 8 = 2 ^ 3 * (2 ^ 251 - 1) from rfl]
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow, testBit_natOfBytesLE, Vector.getElem_set, show (8 * j + k) / 8 = j by omega,
    show (8 * j + k) % 8 = k by omega]
  split_ifs <;> subst_vars <;> first | omega | contradiction | (simp; omega) | (interval_cases k <;> simp; done) | skip
  simp [show 8 * j + k ≥ 3 by omega, show 8 * j + k - 3 < 251 by omega, show 254 ≠ 8 * j + k by omega]

/-- All private keys. -/
theorem ed25519_expandSecret (k : Vector Byte 32) : Spec.Ed25519.expandSecret k.toList =
    (secretScalar k, (first 32 ((SHA512 k (by bound)).toList.drop 32)).toList) := by
  rw [Spec.Ed25519.expandSecret, Fips180.sha512 _ (by simp), Spec.Ed25519.prune, ed25519_decodeLE, toList_first,
    List.take_of_length_le (l := List.drop ..) (by simp)]
  rw [← toList_first 32 _ (by simp), prune, secretScalar, Id.run_pure]

/-- All strings. -/
theorem ed25519_scalarReduce (w : Bytes) :
    Spec.Ed25519.scalarReduce w = ((GF.ofNat L (natOfBytesLE w)).bytesLE 32).toList := by
  rw [Spec.Ed25519.scalarReduce, ed25519_decodeLE, scalar]

theorem ed25519_scalarMulAdd (r k s : Bytes) : Spec.Ed25519.scalarMulAdd r k s =
    ((GF.ofNat L (natOfBytesLE r + natOfBytesLE k * natOfBytesLE s)).bytesLE 32).toList := by
  simp only [Spec.Ed25519.scalarMulAdd, ed25519_decodeLE]; rw [scalar]

private theorem encode_mul (s : ℕ) :
    Spec.Ed25519.encodePoint (Spec.Ed25519.pointMul s Spec.Ed25519.basePoint) = (encode (mul s B)).toList := by
  rw [ed25519_encodePoint, ed25519_pointMul s base]; rfl

theorem ed25519_scalarBase (s : Bytes) : Spec.Ed25519.scalarBase s = (encode (mul (natOfBytesLE s) B)).toList := by
  rw [Spec.Ed25519.scalarBase, ed25519_decodeLE, encode_mul]

/-- All private keys. -/
theorem ed25519_publicKey (k : Vector Byte 32) : Spec.Ed25519.publicKey k.toList = (publicKey k).toList := by
  rw [Spec.Ed25519.publicKey, ed25519_expandSecret, encode_mul]; rfl

private theorem hash (x : Bytes) (h) : Spec.Sha512.sha512 x = (Scheme.Ed25519.H x h).toList := Fips180.sha512 _ _

private theorem challenge_eq (R A : Vector Byte 32) (M hM) :
    natOfBytesLE (Spec.Sha512.sha512 (R.toList ++ A.toList ++ M)) = challenge .Ed25519 R A M hM := by
  rw [challenge, ← hash]; rfl

/-- All private keys, and all messages that SHA-512 admits. -/
theorem ed25519_sign (k : Vector Byte 32) (M : Bytes) (hM : Short M) :
    Spec.Ed25519.sign k.toList M = (sign .Ed25519 k M hM).toList := by
  have r : natOfBytesLE (Spec.Sha512.sha512 ((first 32 ((SHA512 k (by bound)).toList.drop 32)).toList ++ M)) =
      nonce .Ed25519 k M hM := by rw [nonce, ← hash]; rfl
  simp only [Spec.Ed25519.sign, ed25519_expandSecret, encode_mul, ed25519_decodeLE, r, challenge_eq _ _ M hM,
    sign_eq, Vector.toList_append]
  rw [scalar 32 _ (by decide +kernel), ed25519_L, show ∀ a b, GF.ofNat L (a % L + b) = GF.ofNat L (a + b) from
    fun a b => GF.ext (Nat.mod_add_mod ..)]
  rfl

private theorem decoded (s : Vector Byte 32) :
    Spec.Ed25519.decodePoint s.toList = none ∧ decode s = none ∨ ∃ r, ∃ P : edwards25519.Point,
      Spec.Ed25519.decodePoint s.toList = some r ∧ decode s = some P.1 ∧ Represents (extended r) P := by
  have := ed25519_decodePoint s
  cases e : Spec.Ed25519.decodePoint s.toList <;> cases e' : decode s <;> simp [e, e'] at this
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨_, ⟨_, (decode_eq_some.1 e').1⟩, rfl, rfl, this ▸ .ofAffine (⟨_, _⟩ : edwards25519.Point)⟩

/-- All keys, signatures and challenges of the right lengths: the checks of step 1 and the plain equation. -/
theorem ed25519_verifyEquation (A : Vector Byte 32) (σ k : Vector Byte 64) :
    Spec.Ed25519.verifyEquation A.toList σ.toList k.toList ↔ ∃ (A' R' : edwards25519.Point) (S : GF L),
      A = encode A'.1 ∧ σ = encode R'.1 ++ S.bytesLE 32 ∧
      Equation.plain.Holds 8 edwards25519.base R' A' S.val (natOfBytesLE k) := by
  have eq {a r A' R'} (hA : Represents (extended a) A') (hR : Represents (extended r) R') (S k) :
      Spec.Ed25519.pointEqual (Spec.Ed25519.pointMul S Spec.Ed25519.basePoint)
        (Spec.Ed25519.pointAdd r (Spec.Ed25519.pointMul k a)) ↔ Equation.plain.Holds 8 edwards25519.base R' A' S k := by
    have h := represents_mul S base
    have h' := ed25519_pointAdd .. ▸ represents_add hR (represents_mul k hA)
    rw [ed25519_pointEqual h.z h'.z, h.toAffine, h'.toAffine, ← Subtype.ext_iff]; rfl
  have e : σ.toList.drop 32 = (first 32 (σ.toList.drop 32)).toList := (List.take_of_length_le (by simp)).symm
  rw [Spec.Ed25519.verifyEquation, if_no (by simp), e, ← toList_first 32 σ.toList (by simp)]
  simp only [ed25519_decodeLE, ed25519_L]
  constructor
  · intro h
    obtain ⟨h1, -⟩ | ⟨a, A', h1, hA, rA⟩ := decoded A <;> rw [h1] at h
    · cases h
    obtain ⟨h2, -⟩ | ⟨r, R', h2, hR, rR⟩ := decoded (first 32 σ.toList) <;> rw [h2] at h
    · cases h
    rw [Bool.and_eq_true, decide_eq_true_eq, eq rA rR] at h
    refine ⟨A', R', ⟨_, h.1⟩, (decode_eq_some.1 hA).2.symm, ?_, h.2⟩
    rw [(decode_eq_some.1 hR).2, natOfBytesLE_inj (nat_bytesLE 32 ⟨_, h.1⟩ _)]
    exact (halves (n := 32) σ).symm
  · rintro ⟨A', R', S, rfl, rfl, h⟩
    obtain ⟨h1, h2⟩ := first_append (encode R'.1) (S.bytesLE 32) (h := by simp) (h' := by simp)
    have d (P : edwards25519.Point) : ∃ r, Spec.Ed25519.decodePoint (encode P.1).toList = some r ∧
        Represents (extended r) P := by
      obtain ⟨-, h⟩ | ⟨r, P', h, hP, rP⟩ := decoded (encode P.1)
      · cases h.symm.trans (decode_eq_some.2 ⟨P.2, rfl⟩)
      · exact ⟨r, h, encode_inj (decode_eq_some.1 hP).2 ▸ rP⟩
    obtain ⟨a, h3, rA⟩ := d A'
    obtain ⟨r, h4, rR⟩ := d R'
    rw [h1, h2, h3, h4, nat_bytesLE]
    exact Bool.and_eq_true_iff.2 ⟨decide_eq_true S.val_lt, (eq rA rR ..).2 h⟩

variable (A : Vector Byte 32) (M : Bytes) (σ : Vector Byte 64) (hM : Short M)

/-- With the whole digest as the challenge, their check is 5.1.7 with the plain equation. -/
theorem ed25519_verifyEquation_plain :
    Spec.Ed25519.verifyEquation A.toList σ.toList (Spec.Sha512.sha512 (σ.toList.take 32 ++ A.toList ++ M)) =
      verify .plain .Ed25519 A M σ hM := by
  rw [Bool.eq_iff_iff, verify_iff, hash _ (by simp; omega), ed25519_verifyEquation, ← hash]
  refine exists₃_congr fun A' R' S => and_congr_right fun _ => and_congr_right fun e => ?_
  rw [← challenge_eq, e, Vector.toList_append, List.take_left' (by simp)]

/-- What their verification accepts: the plain equation with `k` reduced modulo `L`. -/
theorem ed25519_verify_iff : Spec.Ed25519.verify A.toList M σ.toList ↔ ∃ (A' R' : edwards25519.Point) (S : GF L),
    A = encode A'.1 ∧ σ = encode R'.1 ++ S.bytesLE 32 ∧
    Equation.plain.Holds 8 edwards25519.base R' A' S.val (challenge .Ed25519 (encode R'.1) A M hM % L) := by
  rw [Spec.Ed25519.verify, scalar 64 _ (by decide +kernel), ed25519_verifyEquation, nat_bytesLE, ed25519_decodeLE]
  refine exists₃_congr fun A' R' S => and_congr_right fun _ => and_congr_right fun e => ?_
  rw [← challenge_eq, e, Vector.toList_append, List.take_left' (by simp), GF.val_ofNat]

/-- All keys, signatures and messages: their verification is that of section 6, but refuses the string `extra`. -/
theorem ed25519_verify : Spec.Ed25519.verify A.toList M σ.toList =
    (A != Illustration.extra && first 32 σ.toList != Illustration.extra && Illustration.verify A M σ hM) := by
  have ne (P : edwards25519.Point) : encode P.1 ≠ Illustration.extra :=
    fun e => nomatch Illustration.decode_extra.symm.trans (decode_eq_some.2 ⟨P.2, e⟩)
  rw [Bool.eq_iff_iff]
  simp only [ed25519_verify_iff A M σ hM, Bool.and_eq_true, bne_iff_ne, Illustration.verify_iff]
  constructor
  · rintro ⟨A', R', S, rfl, rfl, h⟩
    obtain ⟨h1, h2⟩ := first_append (encode R'.1) (S.bytesLE 32) (h := by simp) (h' := by simp)
    rw [h1, h2]
    exact ⟨⟨ne _, ne _⟩, A', R', S, (if_no (ne _) ..).trans (decode_eq_some.2 ⟨A'.2, rfl⟩),
      (if_no (ne _) ..).trans (decode_eq_some.2 ⟨R'.2, rfl⟩), rfl, h⟩
  · rintro ⟨⟨hA, hR⟩, A', R', S, h1, h2, h3, h⟩
    rw [Illustration.decode, if_no ‹_›, decode_eq_some] at h1 h2
    exact ⟨A', R', S, h1.2.symm, by rw [h2.2, ← h3]; exact (halves (n := 32) σ).symm, h2.2 ▸ h⟩

/-- For keys in the subgroup that `B` generates, it is 5.1.7 with the plain equation. -/
theorem ed25519_verify_plain {A' : edwards25519.Point} (hA : L • A' = 0) :
    Spec.Ed25519.verify (encode A'.1).toList M σ.toList = verify .plain .Ed25519 (encode A'.1) M σ hM := by
  rw [Bool.eq_iff_iff, ed25519_verify_iff _ M σ hM, verify_iff]
  refine exists₃_congr fun A'' R' S => and_congr_right fun e => and_congr_right fun _ => ?_
  obtain rfl := encode_inj e
  simp only [Equation.Holds, ← nsmul_eq_mod_nsmul _ hA]

/-- For all keys, what it accepts meets the multiplied equation. -/
theorem ed25519_verify_multiplied (h : Spec.Ed25519.verify A.toList M σ.toList) :
    verify .multiplied .Ed25519 A M σ hM := by
  simp only [ed25519_verify A M σ hM, Bool.and_eq_true, bne_iff_ne] at h
  exact Illustration.multiplied_of_verify h.1.1 h.1.2 h.2

/-- Theirs also takes keys and signatures of other lengths, and refuses them. -/
theorem ed25519_verify_length {A σ : Bytes} (h : A.length ≠ 32 ∨ σ.length ≠ 64) : Spec.Ed25519.verify A M σ = false :=
  if_yes (by simpa [or_assoc] using h.imp_right .inl) ..

end Agree.Rfc8032
