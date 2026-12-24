import Agree.Fips202
import Agree.Rfc8032.Common
import Theorems.Rfc8032.Ed448
import VerifiedGarbage.Spec.Ed448

/-! RFC 8032, section 5.2. The outside file has the scheme Ed448 only, and its functions take lists. -/
set_option exponentiation.threshold 1000

namespace Agree.Rfc8032
open Standards Standards.Rfc7748 Standards.Rfc8032 Standards.Rfc8032.Ed448
open VG hiding Byte

/-- Their points are our projective coordinates. -/
def projective (P : Spec.Ed448.Point) : Projective := ⟨P.X, P.Y, P.Z⟩

private theorem pow : Spec.X448.pow = fun (a : F) (e : ℕ) => a ^ e := funext₂ Rfc7748.x448_pow

theorem ed448_L : Spec.Ed448.L = L := by decide +kernel
theorem ed448_d : Spec.Ed448.d = d := rfl
theorem ed448_identity : projective Spec.Ed448.identity = .ofAffine (0, 1) := rfl
theorem ed448_basePoint : projective Spec.Ed448.basePoint = .ofAffine B := rfl

theorem ed448_decodeLE (b : Bytes) : Spec.Ed448.decodeLE b = natOfBytesLE b := by
  induction b with
  | nil => rfl
  | cons a b ih => rw [Spec.Ed448.decodeLE, ih]; rfl

theorem ed448_encodeLE (n x : ℕ) : Spec.Ed448.encodeLE n x = (bytesLE (.ofNat (8 * n) x)).toList := Curve.low_bytes n x

private theorem scalar (n x : ℕ) (h) :
    Spec.Ed448.encodeLE n (x % Spec.Ed448.L) = ((GF.ofNat L x).bytesLE n h).toList := by
  rw [ed448_L]; exact Rfc7748.encode (.ofNat L x) n h

/-- All coordinates, on the curve or not. -/
theorem ed448_pointAdd (P Q : Spec.Ed448.Point) :
    projective (Spec.Ed448.pointAdd P Q) = add (projective P) (projective Q) := by
  simp only [add, projective, sq]; rfl

private theorem represents_mul (s : ℕ) {r} {P : edwards448.Point} (h : Represents (projective r) P) :
    Represents (projective (Spec.Ed448.pointMul s r)) (s • P) :=
  double_add (fun r P => Represents (projective r) P) (fun _ _ => Spec.Ed448.pointMul.eq_def ..)
    (ed448_identity ▸ .ofAffine 0) (fun h h' => ed448_pointAdd .. ▸ represents_add h h') s h

/-- All scalars, and all coordinates of points on the curve. -/
theorem ed448_pointMul (s : ℕ) {r} {P : edwards448.Point} (h : Represents (projective r) P) :
    (projective (Spec.Ed448.pointMul s r)).toAffine = mul s P.1 := by
  rw [(represents_mul s h).toAffine, mul_eq]

private theorem base : Represents (projective Spec.Ed448.basePoint) edwards448.base :=
  ed448_basePoint ▸ .ofAffine edwards448.base

/-- All coordinates with `Z ≠ 0`. -/
theorem ed448_pointEqual {P Q : Spec.Ed448.Point} (hP : (projective P).z ≠ 0) (hQ : (projective Q).z ≠ 0) :
    Spec.Ed448.pointEqual P Q ↔ (projective P).toAffine = (projective Q).toAffine := by
  rw [Spec.Ed448.pointEqual, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]; exact cross hP hQ

/-- All coordinates. -/
theorem ed448_encodePoint (P : Spec.Ed448.Point) :
    Spec.Ed448.encodePoint P = (encode (projective P).toAffine).toList := by
  rw [← low_bytes_nat, Projective.toAffine, nat_encode, mul_comm, Spec.Ed448.encodePoint, pow]; rfl

private theorem recoverX (y : F) (b : Bool) {u v x : F} (hu : u = y ^ 2 - 1) (hv : v = d * y ^ 2 - 1)
    (hx : x = u ^ 3 * v * (u ^ 5 * v ^ 3) ^ ((p - 3) / 4)) : (Spec.Ed448.recoverX y b).map (β := F × F) (·, y) =
    if v * x ^ 2 ≠ u then none
    else if x = 0 ∧ b.toNat = 1 then none else some (if b.toNat ≠ x.val % 2 then -x else x, y) := by
  have : Spec.Ed448.recoverX y b = if v * x * x ≠ u then none else
      if decide (x = 0) && b then none else some (if (x.val % 2 == 1) == b then x else 0 - x) := by
    rw [show u ^ 3 = u * u * u by ring, show u ^ 5 * v ^ 3 = u * u * u * u * u * v * v * v by ring] at hx
    rw [sq] at hu; rw [sq, ← mul_assoc] at hv; subst hu hv hx
    unfold Spec.Ed448.recoverX
    rw [pow]; rfl
  rw [this, sq x, ← mul_assoc, apply_ite (Option.map _), choose_sign]; rfl

/-- All strings of 57 bytes. -/
theorem ed448_decodePoint (s : Vector Byte 57) :
    (Spec.Ed448.decodePoint s.toList).map projective = (decode s).map .ofAffine := by
  have := top_bit (k := 455) (by simpa using natOfBytesLE_lt s)
  simp only [Spec.Ed448.decodePoint, decode, ed448_decodeLE, this, GF.ofNat?]
  rw [if_no (by simp)]
  by_cases h : natOfBytesLE s % 2 ^ 455 < p
  · have := congrArg (Option.map Projective.ofAffine) (recoverX ⟨_, h⟩ ((natOfBytesLE s).testBit 455) rfl rfl rfl)
    rw [dif_yes h, dif_yes (c := _ < Spec.X448.P) h]
    refine .trans (.trans ?_ this) (congrArg _ ?_)
    · change _ = Option.map _ (Option.map _ (Spec.Ed448.recoverX ⟨_, h⟩ _))
      erw [Option.map_map, Option.bind_eq_bind, Option.map_bind]; exact (Option.map_eq_bind ..).symm
    · exact .trans rfl (Option.bind_some ..).symm
  · rw [dif_no h, dif_no (c := _ < Spec.X448.P) h]; rfl

theorem ed448_decodePoint_length {s : Bytes} (h : s.length ≠ 57) : Spec.Ed448.decodePoint s = none := by
  simp [Spec.Ed448.decodePoint, h]

private theorem shake (x : Bytes) (n : ℕ) : Spec.Sha3.shake256 x n = (SHAKE256 x n).toList := Fips202.shake256 x n

/-- All flags of one octet and all contexts. -/
theorem ed448_dom4 (x : ℕ) (h : x ≤ 255) (C : Context) : Spec.Ed448.dom4 x C = dom4 (OCTET x) C := by
  simp [Spec.Ed448.dom4, dom4, ascii, OCTET, BitVec.ofNatLT_eq_ofNat]

theorem ed448_hash (C : Context) (x : Bytes) : Spec.Ed448.hash C x = ((Scheme.Ed448 C).H x).toList := by
  rw [Spec.Ed448.hash, shake, ed448_dom4 0 (by omega)]; rfl

private theorem prune (b : Vector Byte 57) : (natOfBytesLE b &&& (2 ^ 448 - 4)) ||| 2 ^ 447 = natOfBytesLE
    (let b := b.set 0 (b[0] &&& 0xFC); let b := b.set 56 0; b.set 55 (b[55] ||| 0x80)) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  obtain ⟨j, k, hk, rfl⟩ : ∃ j k, k < 8 ∧ i = 8 * j + k := ⟨i / 8, i % 8, by omega⟩
  rw [show 2 ^ 448 - 4 = 2 ^ 2 * (2 ^ 446 - 1) from rfl]
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow, testBit_natOfBytesLE, Vector.getElem_set, show (8 * j + k) / 8 = j by omega,
    show (8 * j + k) % 8 = k by omega]
  split_ifs <;> subst_vars <;> first | omega | contradiction | (simp; omega) | (interval_cases k <;> simp; done) | skip
  simp [show 8 * j + k ≥ 2 by omega, show 8 * j + k - 2 < 446 by omega, show 447 ≠ 8 * j + k by omega]

/-- All private keys. -/
theorem ed448_expandSecret (k : Vector Byte 57) : Spec.Ed448.expandSecret k.toList =
    (secretScalar k, (first 57 ((SHAKE256 k 114).toList.drop 57)).toList) := by
  rw [Spec.Ed448.expandSecret, shake, Spec.Ed448.prune, ed448_decodeLE, toList_first,
    List.take_of_length_le (l := List.drop ..) (by simp)]
  rw [← toList_first 57 _ (by simp), prune, secretScalar, Id.run_pure]

/-- All strings. -/
theorem ed448_scalarReduce (w : Bytes) :
    Spec.Ed448.scalarReduce w = ((GF.ofNat L (natOfBytesLE w)).bytesLE 57).toList := by
  rw [Spec.Ed448.scalarReduce, ed448_decodeLE, scalar]

theorem ed448_scalarMulAdd (r k s : Bytes) : Spec.Ed448.scalarMulAdd r k s =
    ((GF.ofNat L (natOfBytesLE r + natOfBytesLE k * natOfBytesLE s)).bytesLE 57).toList := by
  simp only [Spec.Ed448.scalarMulAdd, ed448_decodeLE]; rw [scalar]

private theorem encode_mul (s : ℕ) :
    Spec.Ed448.encodePoint (Spec.Ed448.pointMul s Spec.Ed448.basePoint) = (encode (mul s B)).toList := by
  rw [ed448_encodePoint, ed448_pointMul s base]; rfl

theorem ed448_scalarBase (s : Bytes) : Spec.Ed448.scalarBase s = (encode (mul (natOfBytesLE s) B)).toList := by
  rw [Spec.Ed448.scalarBase, ed448_decodeLE, encode_mul]

/-- All private keys. -/
theorem ed448_publicKey (k : Vector Byte 57) : Spec.Ed448.publicKey k.toList = (publicKey k).toList := by
  rw [Spec.Ed448.publicKey, ed448_expandSecret, encode_mul]; rfl

private theorem challenge_eq (C : Context) (R A : Vector Byte 57) (M) :
    natOfBytesLE (Spec.Ed448.hash C (R.toList ++ A.toList ++ M)) = challenge (.Ed448 C) R A M := by
  rw [challenge, ← ed448_hash]; rfl

/-- All private keys, contexts and messages. -/
theorem ed448_sign (k : Vector Byte 57) (C : Context) (M : Bytes) :
    Spec.Ed448.sign k.toList C M = (sign (.Ed448 C) k M).toList := by
  have r : natOfBytesLE (Spec.Ed448.hash C ((first 57 ((SHAKE256 k 114).toList.drop 57)).toList ++ M)) =
      nonce (.Ed448 C) k M := by rw [nonce, ← ed448_hash]; rfl
  simp only [Spec.Ed448.sign, ed448_expandSecret, encode_mul, ed448_decodeLE, r, challenge_eq, sign_eq,
    Vector.toList_append]
  rw [scalar 57 _ (by decide +kernel), ed448_L, show ∀ a b, GF.ofNat L (a % L + b) = GF.ofNat L (a + b) from
    fun a b => GF.ext (Nat.mod_add_mod ..)]
  rfl

private theorem decoded (s : Vector Byte 57) :
    Spec.Ed448.decodePoint s.toList = none ∧ decode s = none ∨ ∃ r, ∃ P : edwards448.Point,
      Spec.Ed448.decodePoint s.toList = some r ∧ decode s = some P.1 ∧ Represents (projective r) P := by
  have := ed448_decodePoint s
  cases e : Spec.Ed448.decodePoint s.toList <;> cases e' : decode s <;> simp [e, e'] at this
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨_, ⟨_, (decode_eq_some.1 e').1⟩, rfl, rfl, this ▸ .ofAffine (⟨_, _⟩ : edwards448.Point)⟩

/-- All keys, signatures and challenges of the right lengths: the checks of step 1 and the multiplied equation. -/
theorem ed448_verifyEquation (A : Vector Byte 57) (σ : Vector Byte 114) (k : Vector Byte 57) :
    Spec.Ed448.verifyEquation A.toList σ.toList k.toList ↔ ∃ (A' R' : edwards448.Point) (S : GF L),
      A = encode A'.1 ∧ σ = encode R'.1 ++ S.bytesLE 57 ∧
      Equation.multiplied.Holds 4 edwards448.base R' A' S.val (natOfBytesLE k) := by
  have eq {a r A' R'} (hA : Represents (projective a) A') (hR : Represents (projective r) R') (S k) :
      Spec.Ed448.pointEqual (Spec.Ed448.pointMul 4 (Spec.Ed448.pointMul S Spec.Ed448.basePoint))
        (Spec.Ed448.pointAdd (Spec.Ed448.pointMul 4 r) (Spec.Ed448.pointMul 4 (Spec.Ed448.pointMul k a))) ↔
        Equation.multiplied.Holds 4 edwards448.base R' A' S k := by
    have h := represents_mul 4 (represents_mul S base)
    have h' := ed448_pointAdd .. ▸ represents_add (represents_mul 4 hR) (represents_mul 4 (represents_mul k hA))
    rw [ed448_pointEqual h.z h'.z, h.toAffine, h'.toAffine, ← Subtype.ext_iff]; rfl
  have e : σ.toList.drop 57 = (first 57 (σ.toList.drop 57)).toList := (List.take_of_length_le (by simp)).symm
  rw [Spec.Ed448.verifyEquation, if_no (by simp), e, ← toList_first 57 σ.toList (by simp)]
  simp only [ed448_decodeLE, ed448_L]
  constructor
  · intro h
    obtain ⟨h1, -⟩ | ⟨a, A', h1, hA, rA⟩ := decoded A <;> rw [h1] at h
    · cases h
    obtain ⟨h2, -⟩ | ⟨r, R', h2, hR, rR⟩ := decoded (first 57 σ.toList) <;> rw [h2] at h
    · cases h
    rw [Bool.and_eq_true, decide_eq_true_eq, eq rA rR] at h
    refine ⟨A', R', ⟨_, h.1⟩, (decode_eq_some.1 hA).2.symm, ?_, h.2⟩
    rw [(decode_eq_some.1 hR).2, natOfBytesLE_inj (nat_bytesLE 57 ⟨_, h.1⟩ _)]
    exact (halves (n := 57) σ).symm
  · rintro ⟨A', R', S, rfl, rfl, h⟩
    obtain ⟨h1, h2⟩ := first_append (encode R'.1) (S.bytesLE 57) (h := by simp) (h' := by simp)
    have d (P : edwards448.Point) : ∃ r, Spec.Ed448.decodePoint (encode P.1).toList = some r ∧
        Represents (projective r) P := by
      obtain ⟨-, h⟩ | ⟨r, P', h, hP, rP⟩ := decoded (encode P.1)
      · cases h.symm.trans (decode_eq_some.2 ⟨P.2, rfl⟩)
      · exact ⟨r, h, encode_inj (decode_eq_some.1 hP).2 ▸ rP⟩
    obtain ⟨a, h3, rA⟩ := d A'
    obtain ⟨r, h4, rR⟩ := d R'
    rw [h1, h2, h3, h4, nat_bytesLE]
    exact Bool.and_eq_true_iff.2 ⟨decide_eq_true S.val_lt, (eq rA rR ..).2 h⟩

/-- All keys, contexts, messages and signatures: their verification is 5.2.7 with the multiplied equation. -/
theorem ed448_verify (A : Vector Byte 57) (C : Context) (M : Bytes) (σ : Vector Byte 114) :
    Spec.Ed448.verify A.toList C M σ.toList = verify .multiplied (.Ed448 C) A M σ := by
  rw [Spec.Ed448.verify, decide_eq_true C.2, Bool.true_and, ed448_scalarReduce, Bool.eq_iff_iff, ed448_verifyEquation,
    verify_iff, nat_bytesLE]
  refine exists₃_congr fun A' R' S => and_congr_right fun _ => and_congr_right fun e => ?_
  rw [← challenge_eq, e, Vector.toList_append, List.take_left' (by simp), GF.val_ofNat]
  exact Equation.mod (order_edwards448.2 ▸ card_nsmul_eq_zero' (x := A') :)

/-- Theirs also takes longer contexts, and keys and signatures of other lengths, and refuses them. -/
theorem ed448_verify_length {A C σ : Bytes} (M : Bytes) (h : A.length ≠ 57 ∨ σ.length ≠ 114 ∨ 255 < C.length) :
    Spec.Ed448.verify A C M σ = false := by
  rw [Spec.Ed448.verify, Spec.Ed448.verifyEquation]
  by_cases 255 < C.length
  · simp [*]
  · rw [if_yes (by simp; tauto), Bool.and_false]

end Agree.Rfc8032
