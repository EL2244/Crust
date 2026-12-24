import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Theorems.Fips186.Eddsa
import Theorems.Fips186Second.Basics

/-! # The second text of FIPS 186-5: EdDSA -/
namespace Standards.Fips186Second
open Rfc8032 (natOfBytesLE_inj Equation)

theorem natOfBytesLE_littleEndian {size N : ℕ} (h) : natOfBytesLE (littleEndian size N h) = N := by
  simp [littleEndian, octetString_agrees, Fips186.integerToOctetString, bytesBE, natOfBytesLE_bytesLE]

namespace Scheme
variable {p size : ℕ} [NeZero p] (X : Scheme p size)

theorem natOfBytesLE_encode (P : GF p × GF p) :
    natOfBytesLE (X.encode P) = P.2.val + 2 ^ (8 * size - 1) * (P.1.val % 2) := natOfBytesLE_littleEndian _

variable [GF.OddPrime p]

private theorem mem_roots (h : p % 4 = 3 ∨ p % 8 = 5) (x : GF p) : x ∈ roots (x ^ 2) := by
  have sq : IsSquare (x ^ 2) := ⟨x, sq x⟩
  have pm {t : GF p} (e : t ^ 2 = x ^ 2) : x = t ∨ -t = x := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with rfl | rfl <;> simp
  unfold roots
  by_cases c : p % 4 = 3
  · simpa [c, eq_comm] using pm (Rfc8032.sqrt_three c sq)
  have h := h.resolve_left c
  have i : ((2 : GF p) ^ ((p - 1) / 4)) ^ 2 = -1 := by
    rw [← pow_mul, show (p - 1) / 4 * 2 = p / 2 by omega]
    refine ((GF.pow_half 2 GF.two_ne_zero').resolve_left fun ⟨s, _⟩ => ?_).2
    have := (ZMod.exists_sq_eq_two_iff (GF.OddPrime.two_lt (p := p)).ne').1 (by simpa [map_ofNat] using s.map GF.equivZMod)
    omega
  simp only [c, ite_false, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left]
  rcases Rfc8032.sqrt_five h sq with e | e
  · have := pm e; tauto
  · have := pm (t := _ * 2 ^ ((p - 1) / 4)) (by rw [mul_pow, e, i]; ring); tauto

variable [X.curve.Complete]

/-- 7.3. -/
theorem decode_eq_some (h : p % 4 = 3 ∨ p % 8 = 5) (s : Vector Byte size) (P : GF p × GF p) :
    X.decode s = some P ↔ X.curve.OnCurve P ∧ X.encode P = s := by
  have sound {Q} (e : X.decode s = some Q) : X.curve.OnCurve Q ∧ X.encode Q = s := by
    simpa [Edwards.OnCurve] using List.find?_some e
  refine ⟨sound, ?_⟩
  rintro ⟨on, rfl⟩
  obtain ⟨x, y⟩ := P
  have second (P) : natOfBytesLE (X.encode P) % 2 ^ (8 * size - 1) = P.2.val := by
    rw [natOfBytesLE_encode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (P.2.val_lt.trans_le X.fits.2.1)]
  have square : (y ^ 2 - 1) / (X.curve.d * y ^ 2 - X.curve.a) = x ^ 2 := by
    rw [Rfc8032.onCurve_iff.1 on, ← neg_div_neg_eq, neg_sub, neg_sub]
  obtain ⟨⟨x', y'⟩, e⟩ := Option.isSome_iff_exists.1 (show (X.decode (X.encode (x, y))).isSome from by
    simp only [decode, second, GF.ofNat_val, square, List.find?_isSome]
    exact ⟨(x, y), List.mem_map_of_mem (mem_roots h x), decide_eq_true ⟨on, rfl⟩⟩)
  obtain ⟨on', e'⟩ := sound e
  obtain rfl : y' = y := GF.ext ((second (x', y')).symm.trans (e' ▸ second (x, y)))
  have parity : x'.val % 2 = x.val % 2 := by simpa [natOfBytesLE_encode] using congrArg (natOfBytesLE ·.toList) e'
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((Rfc8032.onCurve_iff.1 on').trans (Rfc8032.onCurve_iff.1 on).symm) with rfl | rfl
  · exact e
  · by_cases h0 : x = 0
    · simpa [h0] using e
    · have := Rfc8032.val_neg_mod_two h0; omega

theorem toAffine_times (k : ℕ) (P : X.curve.Point) : (X.times k P.1).toAffine = X.curve.mul k P.1 :=
  ((Edwards.Represents.ofAffine P).mul k).toAffine.trans (Edwards.Point.val_nsmul k P)

/-- 7.7: the condition is the verification equation in the group of the curve. -/
theorem identity_iff (c t u : ℕ) (G R Q : X.curve.Point) :
    (X.curve.mulExtended c (X.curve.addExtended (X.times t G.1)
      (X.curve.addExtended (.ofAffine R.1) (X.times u Q.1)).neg)).toAffine = (0, 1) ↔
      X.curve.mul (c * t) G.1 = X.curve.add (X.curve.mul c R.1) (X.curve.mul (c * u) Q.1) := by
  have of := Edwards.Represents.ofAffine (E := X.curve.toEdwards)
  simp only [← Edwards.Point.val_nsmul, ← Edwards.Point.val_add, ← Subtype.ext_iff]
  rw [times, times, ((((of G).mul t).add ((of R).add ((of Q).mul u)).neg).mul c).toAffine, mul_nsmul', mul_nsmul',
    ← nsmul_add, ← sub_eq_add_neg, nsmul_sub, ← sub_eq_zero (a := c • t • G)]
  exact (Subtype.ext_iff (a2 := (0 : X.curve.Point))).symm

end Scheme

open Fips186 (EdDSA)
open Fips186.EdDSA (SHA512 SHAKE256)

theorem dom_agrees (f : Byte) (C : Context) :
    dom "SigEd25519 no Ed25519 collisions" f C = Rfc8032.dom2 f C ∧ dom "SigEd448" f C = Rfc8032.dom4 f C := by
  have : BitVec.ofNat 8 C.val.length = Rfc8032.OCTET _ C.2 :=
    BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (Nat.lt_succ_of_le C.2))
  simp [dom, Rfc8032.dom2, Rfc8032.dom4, Rfc8032.ascii, this]

/-- The four schemes, by the parameter sets of the first text. -/
def Scheme.of (prehashed : Bool) (C : Context) : (E : EdDSA) → Scheme E.p E.octets
  | .Ed25519 => if prehashed then Ed25519ph C else Ed25519
  | .Ed448 => if prehashed then Ed448ph C else Ed448 C

variable (ph : Bool) (C : Context) (E : EdDSA)

theorem parameters_agree : (Scheme.of ph C E).curve = E.D ∧ (Scheme.of ph C E).c = E.c := by
  cases E <;> cases ph <;> exact ⟨rfl, rfl⟩

private instance : GF.OddPrime E.p := by cases E <;> infer_instance

private instance : E.D.Complete := by
  cases E
  · exact Sp800186.curves_eq_rfc7748.2.2.1 ▸ inferInstanceAs Rfc7748.edwards25519.Complete
  · exact inferInstanceAs Rfc7748.edwards448.Complete

private instance : (Scheme.of ph C E).curve.Complete := (parameters_agree ph C E).1 ▸ inferInstance

private theorem base : E.D.OnCurve E.D.G := by cases E <;> exact show _ = _ by decide +kernel

theorem encode_agrees : (Scheme.of ph C E).encode = E.encode := by
  funext ⟨x, y⟩
  refine natOfBytesLE_inj ((Scheme.natOfBytesLE_encode ..).trans ?_)
  cases E
  · exact (Rfc8032.Ed25519.nat_encode x y).symm
  · set_option exponentiation.threshold 455 in exact (Rfc8032.Ed448.nat_encode x y).symm

theorem decode_agrees : (Scheme.of ph C E).decode = E.decode := by
  ext s P
  rw [Scheme.decode_eq_some _ (by cases E <;> decide +kernel), EdDSA.decode_eq_some, encode_agrees,
    (parameters_agree ph C E).1]

private theorem times (k : ℕ) : ((Scheme.of ph C E).times k (Scheme.of ph C E).curve.G).toAffine = E.D.mul k E.D.G :=
  (Scheme.toAffine_times _ k ⟨_, (parameters_agree ph C E).1 ▸ base E⟩).trans (by simp only [(parameters_agree ph C E).1])

private theorem clamp {c top : ℕ} (h : c ≤ top) (N i : ℕ) : (2 ^ top + N % 2 ^ top - N % 2 ^ c).testBit i =
    (i = top || c ≤ i && i < top && N.testBit i) := by
  have e : 2 ^ top + N % 2 ^ top - N % 2 ^ c = 2 ^ top * 1 + 2 ^ c * (N % 2 ^ top / 2 ^ c) := by
    have := Nat.div_add_mod (N % 2 ^ top) (2 ^ c)
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 h)] at this; omega
  rw [e, Nat.testBit_two_pow_mul_add _ ((Nat.mul_div_le ..).trans_lt (Nat.mod_lt _ (by positivity))),
    Nat.testBit_two_pow_mul, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  grind [Nat.testBit_one_eq_true_iff_self_eq_zero]

private theorem sha512_eq (x : Bytes) (h : x.length < 2 ^ 125) :
    (sha512 (bitsOfBytesMsb x)).map (bytesOfBitsMsb (n := 64)) = some (SHA512 x h) := by
  rw [sha512, dif_yes (by simp; omega)]; rfl

theorem expand_agrees (d : Vector Byte E.octets) :
    (Scheme.of ph C E).expand d = some (E.s (E.H d), (E.hdigest2 (E.H d)).toList) := by
  have bit (X : Bytes) (i : ℕ) : (natOfBytesLE X).testBit i = (bitsOfBytesLsb X)[i]?.getD false := by
    rw [← natOfBitsLsb_bitsOfBytesLsb, testBit_natOfBitsLsb]
  cases E
  · have : (Scheme.of ph C .Ed25519).expand d = Ed25519.expand d := by cases ph <;> rfl
    rw [this, Scheme.expand, show Ed25519.H (Ed25519.order d) = _ from sha512_eq d (by simp [EdDSA.octets]), EdDSA.hdigest2_Ed25519]
    refine congrArg some (Prod.ext (Nat.eq_of_testBit_eq fun i => ?_) (by simp [first, List.take_of_length_le]))
    rw [EdDSA.testBit_s_Ed25519]
    refine (clamp (by decide) ..).trans ?_
    simp [bit, EdDSA.H, first, List.take_of_length_le, Ed25519]; rfl
  · have : (Scheme.of ph C .Ed448).expand d = (Ed448 C).expand d := by cases ph <;> rfl
    rw [this, Scheme.expand, show (Ed448 C).H ((Ed448 C).order d) = some (SHAKE256 d 912) from rfl, EdDSA.hdigest2_Ed448]
    refine congrArg some (Prod.ext (Nat.eq_of_testBit_eq fun i => ?_) (by simp [first, List.take_of_length_le]; rfl))
    rw [EdDSA.testBit_s_Ed448]
    set_option exponentiation.threshold 447 in refine (clamp (show 2 ≤ 447 by decide) ..).trans ?_
    simp [bit, EdDSA.H, first, List.take_of_length_le]

theorem eddsaKeyPair_agrees : (Scheme.of ph C E).keyPair = E.keyPair := by
  funext d
  cases d <;> simp [Scheme.keyPair, EdDSA.keyPair, EdDSA.publicKey, expand_agrees, times, encode_agrees]

variable {ph C E} {d Q R S : Vector Byte E.octets}

private theorem sign_eq {M : Bits} {r u : ℕ} (hr : (Scheme.of ph C E).challenge (E.hdigest2 (E.H d)) M = some r)
    (hu : (Scheme.of ph C E).challenge ((E.encode (E.D.mul r E.D.G)).toList ++ Q.toList) M = some u) :
    (Scheme.of ph C E).sign d Q M =
      some (E.encode (E.D.mul r E.D.G) ++ E.encodeInteger ((r + u * E.s (E.H d) : ℤ) mod E.D.n)) := by
  simp only [Scheme.sign, expand_agrees, hr, times, encode_agrees, hu, Option.bind_eq_bind, Option.bind_some, pure]
  congr 2
  refine natOfBytesLE_inj ((natOfBytesLE_littleEndian _).trans (.trans ?_ (Rfc8032.nat_bytesLE ..).symm))
  rw [(parameters_agree ph C E).1]
  exact_mod_cast (coe_mod (r + u * E.s (E.H d)) E.D.n).symm

/-- The equation that the flag selects. -/
abbrev equation (cofactor : Bool) : Equation := if cofactor then .multiplied else .plain

private theorem verify_eq {M : Bits} {u : ℕ} {cofactor : Bool}
    (hu : (Scheme.of ph C E).challenge (R.toList ++ Q.toList) M = some u) :
    (Scheme.of ph C E).verify cofactor Q M R S = some ((E.decode R).any fun R' => natOfBytesLE S < E.D.n &&
      (E.decode Q).any fun Q' => E.holds (equation cofactor) (natOfBytesLE S) u R' Q') := by
  have on {s P} (e : E.decode s = some P) : (Scheme.of ph C E).curve.OnCurve P :=
    (parameters_agree ph C E).1 ▸ (E.decode_eq_some.1 e).1
  simp only [Scheme.verify, decode_agrees, hu]
  rcases hR : E.decode R with _ | R' <;> rcases hQ : E.decode Q with _ | Q' <;> try simp
  have e (c) := Scheme.identity_iff (Scheme.of ph C E) c (natOfBytesLE S) u ⟨_, (parameters_agree ph C E).1 ▸ base E⟩
    ⟨_, on hR⟩ ⟨_, on hQ⟩
  have one : E.D.mul 1 R' = R' :=
    (Edwards.Point.val_nsmul 1 (⟨R', (E.decode_eq_some.1 hR).1⟩ : E.D.Point)).symm.trans (by rw [one_nsmul])
  simp only [e]
  simp only [(parameters_agree ph C E).1, (parameters_agree ph C E).2]
  cases cofactor <;> by_cases h : natOfBytesLE S < E.D.n <;> simp [h, equation, EdDSA.holds, one, Nat.not_le.2, Nat.not_lt.1]

variable {M : Bytes}

private theorem append {X : Bytes} : bitsOfBytesMsb (X ++ M) = bitsOfBytesMsb X ++ bitsOfBytesMsb M ∧
    bitsOfBytesLsb (X ++ M) = bitsOfBytesLsb X ++ bitsOfBytesLsb M := ⟨List.flatMap_append, List.flatMap_append⟩

private theorem challenge_eq {p size : ℕ} [NeZero p] {X : Scheme p size} {o M m h} (e : X.prehash M = some m)
    (e' : X.H (X.order (X.dom ++ o) ++ m) = some h) : X.challenge o M = some (natOfBytesLE h) := by
  simp [Scheme.challenge, e, e']

private theorem digest (X : Bytes) (h : E = .Ed25519 → (X ++ M).length < 2 ^ 125) :
    (Scheme.of false C E).challenge X ((Scheme.of false C E).order M) = some (natOfBytesLE <|
      if e : E = .Ed25519 then SHA512 (X ++ M) (h e) else SHAKE256 (Rfc8032.dom4 0 C ++ X ++ M) 912) := by
  cases E
  · exact challenge_eq rfl ((congrArg Ed25519.H append.1.symm).trans (sha512_eq (X ++ M) (h rfl)))
  · rw [← (dom_agrees 0 C).2]
    exact challenge_eq rfl (congrArg (Ed448 C).H append.2.symm)

private theorem digest_prehashed (X : Bytes) (hM : E.Short 0 M) (h) :
    (Scheme.of true C E).challenge X ((Scheme.of true C E).order M) = some (natOfBytesLE <|
      if E = .Ed25519 then SHA512 (Rfc8032.dom2 1 C ++ X ++ E.prehash M hM) h
      else SHAKE256 (Rfc8032.dom4 1 C ++ X ++ E.prehash M hM) 912) := by
  revert h
  rw [← (dom_agrees 1 C).1, ← (dom_agrees 1 C).2]
  intro h
  cases E
  · refine challenge_eq ?_ ((congrArg Ed25519.H append.1.symm).trans (sha512_eq _ h))
    exact (congrArg (Option.map _) (dif_yes (show (bitsOfBytesMsb M).length < _ by have := hM rfl; simp; omega) ..)).trans
      (congrArg some (bitsOfBytesMsb_bytesOfBitsMsb (n := 64) _).symm)
  · exact challenge_eq (congrArg some (bitsOfBytesLsb_bytesOfBitsLsb (n := 64) _).symm)
      (congrArg (Ed448 C).H append.2.symm)

private theorem taken (X : Bytes) (l : X.length ≤ 2 * E.octets) (hM : E.Short 64 M) (e : E = .Ed25519) :
    (X ++ M).length < 2 ^ 125 := by
  have := hM e; subst e; simp [EdDSA.octets] at *; omega

/-- For messages of whole octets that SHA-512 takes. -/
theorem Scheme.sign_agrees (hM) :
    (Scheme.of false C E).sign d Q ((Scheme.of false C E).order M) = some (E.sign M d Q C hM) :=
  (sign_eq (digest _ (taken _ (by simp; omega) hM)) (digest _ (taken _ (by simp; omega) hM))).trans <| by
    simp only [EdDSA.sign, List.append_assoc]

theorem Scheme.verify_agrees (cofactor : Bool) (hM) :
    (Scheme.of false C E).verify cofactor Q ((Scheme.of false C E).order M) R S =
      some (E.verify (equation cofactor) M (R ++ S) Q C hM) := by
  rw [verify_eq (digest _ (taken _ (by simp; omega) hM))]
  have a (h) : first E.octets (R ++ S).toList h = R := (Rfc8032.first_append R S (h' := by simp)).1
  have b (h) : first E.octets ((R ++ S).toList.drop E.octets) h = S := (Rfc8032.first_append R S (h := by simp)).2
  simp only [EdDSA.verify, a, b, Id.run, pure, List.append_assoc]
  cases E.decode R <;> cases E.decode Q <;> by_cases h : natOfBytesLE S < E.D.n <;> simp [h]

private theorem short (X : Bytes) (l : X.length ≤ 2 * E.octets) (Y : Vector Byte 64) :
    (Rfc8032.dom2 1 C ++ X ++ Y.toList).length < 2 ^ 125 := by
  have := C.2
  have : E.octets ≤ 57 := by cases E <;> decide
  have : (Rfc8032.ascii "SigEd25519 no Ed25519 collisions").length = 32 := by decide +kernel
  simp [Rfc8032.dom2]
  omega

theorem Scheme.signPrehash_agrees (hM) :
    (Scheme.of true C E).sign d Q ((Scheme.of true C E).order M) = some (E.signPrehash M d Q C hM) :=
  (sign_eq (digest_prehashed _ hM (short (E := E) _ (by simp; omega) _))
    (digest_prehashed _ hM (short (E := E) _ (by simp; omega) _))).trans <| by
    simp only [EdDSA.signPrehash, List.append_assoc]

theorem Scheme.verifyPrehash_agrees (cofactor : Bool) (hM) :
    (Scheme.of true C E).verify cofactor Q ((Scheme.of true C E).order M) R S =
      some (E.verifyPrehash (equation cofactor) M (R ++ S) Q C hM) := by
  rw [verify_eq (digest_prehashed _ hM (short (E := E) _ (by simp; omega) _))]
  have a (h) : first E.octets (R ++ S).toList h = R := (Rfc8032.first_append R S (h' := by simp)).1
  have b (h) : first E.octets ((R ++ S).toList.drop E.octets) h = S := (Rfc8032.first_append R S (h := by simp)).2
  simp only [EdDSA.verifyPrehash, a, b, Id.run, pure]
  simp only [Vector.toList_append, List.append_assoc]
  cases E.decode R <;> cases E.decode Q <;> by_cases h : natOfBytesLE S < E.D.n <;> simp [h]

/-- Longer messages, which the first text excludes, are refused. -/
theorem Ed25519_long {M : Bits} (h : 2 ^ 128 ≤ M.length) (d Q : Vector Byte 32) :
    Ed25519.sign d Q M = none ∧ (Ed25519ph C).sign d Q M = none := by
  have (X : Bits) : sha512 (X ++ M) = none := dif_no (by simp; omega) ..
  have e : sha512 M = none := this []
  constructor <;> simp [Scheme.sign, Scheme.challenge, Ed25519ph, Ed25519, this, e]

end Standards.Fips186Second
