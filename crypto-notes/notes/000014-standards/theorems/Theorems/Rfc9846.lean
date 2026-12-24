import Standards.Rfc9846.Kernel
import Standards.Rfc9846.Lemmas
import Standards.X690.Lemmas
import Theorems.Fips186.Ecdsa
import Theorems.Rfc7748
import Theorems.Rfc8017
import Theorems.Rfc8032
import Theorems.Sp80056a.ECC
import Theorems.Sp80056a.Groups

/-! Both peers compute the same shared secret, and signatures verify. -/
namespace Standards.Rfc9846
open Sp80056a Sp800186
variable {K : Fq}

/-! ## 4.3.3 -/

/-- What the private key signs, the public key verifies. -/
def SignatureScheme.Correct (A : SignatureScheme) (sk : A.PrivateKey) (pk : A.PublicKey) : Prop :=
  ∀ r M h S, A.sign sk r M h = some (some S) → A.verify pk M S h

section
open Rfc8017 Rfc8032

theorem rsa_pkcs1_correct {value Hash id P K} (h : KeyPair P K) : (rsa_pkcs1 value Hash id).Correct K P :=
  fun _ _ _ _ e => decide_eq_true ((RSASSA_PKCS1_V1_5_VERIFY_iff h).2 (Option.some.inj e))

theorem rsa_pss_correct {value Hash h' P K} (h : KeyPair P K) : (rsa_pss value Hash h').Correct K P :=
  fun _ _ _ _ e => (RSASSA_PSS_VERIFY_iff h).2 ⟨_, Option.some.inj e⟩

private theorem first_toList {n} (x : Vector Byte n) (h) : first n x.toList h = x :=
  Vector.toList_inj.1 (List.take_of_length_le (by simp))

theorem ed25519_correct (e k) : (ed25519 e).Correct k (Ed25519.publicKey k) := by
  intro _ M _ S e
  dsimp only at e ⊢
  rw [← Option.some.inj (Option.some.inj e), dif_yes (Vector.length_toList ..), first_toList]
  exact Ed25519.verify_sign ..

theorem ed448_correct (e k) : (ed448 e).Correct k (Ed448.publicKey k) := by
  intro _ M _ S e
  dsimp only at e ⊢
  rw [← Option.some.inj (Option.some.inj e), dif_yes (Vector.length_toList ..), first_toList]
  exact Ed448.verify_sign ..

end

/-- An ECDSA signature is accepted if it is the DER encoding of a pair that FIPS 186-5 accepts. -/
theorem ecdsa_verify_iff {value handshake} {D : Domain K} {Hash h Q M S hM h'} :
    (ecdsa value handshake D Hash h).verify Q M S hM ↔ ∃ r s, (ECDSA_Sig_Value r s).encode = some S ∧
      Fips186.ECDSA.verify D Hash (bitsOfBytesMsb M) r s Q h' := by
  simp only [← X690.Value.decode_eq_some, ECDSA_Sig_Value]
  split
  · rename_i e; simp only [e, Option.some.injEq, X690.Value.sequence.injEq, List.cons.injEq, X690.Value.integer.injEq]
    exact ⟨fun v => ⟨_, _, ⟨rfl, rfl, trivial⟩, v⟩, by rintro ⟨_, _, ⟨rfl, rfl, -⟩, v⟩; exact v⟩
  · rename_i e; exact ⟨nofun, fun ⟨_, _, d, _⟩ => (e _ _ d).elim⟩

theorem ecdsa_correct [K.Valid] {D : Domain K} [D.Valid] {value handshake Hash h} (d) :
    (ecdsa value handshake D Hash h).Correct d (D.mul d.val D.G) := by
  intro k M _ S e
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨σ, e, f⟩ := e
  obtain ⟨r, s, rfl, v⟩ := Fips186.ECDSA.verify_sign Hash D e
  exact ecdsa_verify_iff.2 ⟨_, _, Option.some.inj f, v⟩

/-! ## 4.3.8, 7.4 -/

/-- Both sides compute the same secret from the share of the other, or both abort. -/
def Group.Agree (G : Group) (a b : G.Key) : Prop :=
  G.sharedSecret a (G.key_exchange b) = G.sharedSecret b (G.key_exchange a)

/-- They do not abort. -/
def Group.Completes (G : Group) (a b : G.Key) : Prop := G.sharedSecret a (G.key_exchange b) ≠ none

theorem natOfBytesBE_element (x : K) : natOfBytesBE (fieldElementToByteString x) = Fq.val x := by
  rw [fieldElementToByteString_eq]
  exact (Sec1.octetsToInteger_elementToOctets x).trans (by cases K <;> rfl)

/-- This is the uncompressed form of SEC 1. -/
theorem UncompressedPointRepresentation_eq (Q : K × K) :
    (UncompressedPointRepresentation Q).toList = Sec1.pointToOctets false (some Q) := by
  simp only [UncompressedPointRepresentation, Vector.toList_append]
  simp [Sec1.pointToOctets, fieldElementToByteString_eq]
  rfl

/-- The valid shares are the representations of the points of the curve. -/
theorem validatePoint_eq_some (D : Domain K) {peer Q} :
    validatePoint D peer = some Q ↔ peer = UncompressedPointRepresentation Q ∧ D.OnCurve (some Q) := by
  have parts (Q : K × K) : (UncompressedPointRepresentation Q).toList =
      4 :: ((fieldElementToByteString Q.1).toList ++ (fieldElementToByteString Q.2).toList) := by
    simp only [UncompressedPointRepresentation, Vector.toList_append]; rfl
  have inj {x : Vector Byte _} {a : K} (e : natOfBytesBE x = Fq.val a) : x = fieldElementToByteString a :=
    Sec1.octetsToInteger_injective (e.trans (natOfBytesBE_element a).symm)
  simp only [validatePoint, Option.ite_none_right_eq_some, ECC.partialValidation_eq_some_iff, Point.val,
    Option.map_some, Option.some.injEq, Prod.mk.injEq, ← and_assoc]
  refine and_congr_left fun _ => ⟨fun ⟨⟨h, x⟩, y⟩ => Vector.toList_inj.1 ?_, ?_⟩
  · rw [parts, ← inj x, ← inj y, ← h, toList_first, toList_first, ← List.drop_drop,
      List.take_of_length_le (l := List.drop _ (List.drop ..)) (by simp [coordinate_length]; omega), List.take_append_drop]
    exact (List.drop_eq_getElem_cons (i := 0) (by simp)).trans rfl
  · rintro rfl
    simp [parts, natOfBytesBE_element, ← Vector.getElem_toList, Nat.add_comm 1, List.take_of_length_le]

/-- The check of the subgroup is not needed. -/
theorem mul_n_eq_none [K.Valid] (D : Domain K) [D.Valid] (h : D.h = 1) {Q} (hQ : D.OnCurve Q) : D.mul D.n Q = none := by
  have := card_nsmul_eq_zero' (x := (⟨Q, hQ⟩ : D.Point))
  rw [Domain.Valid.card, h, one_mul, ← Curve.Point.val_eq_none, Curve.Point.val_nsmul] at this
  exact this

theorem ecdhe_agree [K.Valid] {D : Domain K} [D.Valid] (hn : ¬D.n ∣ D.h) (value) {a b : ECC.KeyPair D}
    (ha : a.Matches) (hb : b.Matches) : (ecdhe value D).Agree a b ∧ (ecdhe value D).Completes a b := by
  have valid {k : ECC.KeyPair D} (h : k.Matches) : validatePoint D (UncompressedPointRepresentation k.Q) = some k.Q :=
    (validatePoint_eq_some D).2 ⟨rfl, ((ECC.fullValidation_eq_some_iff D).1 (ECC.Method.validate_matches .fully h)).1
      |> (ECC.partialValidation_eq_some_iff D).1 |>.2⟩
  simpa [Group.Agree, Group.Completes, valid ha, valid hb] using ⟨ECC.CDH_comm ha hb, ECC.CDH_ne_none hn a.d hb⟩

theorem secp_agree :
    (∀ a b, a.Matches → b.Matches → secp256r1.Agree a b ∧ secp256r1.Completes a b) ∧
    (∀ a b, a.Matches → b.Matches → secp384r1.Agree a b ∧ secp384r1.Completes a b) ∧
    ∀ a b, a.Matches → b.Matches → secp521r1.Agree a b ∧ secp521r1.Completes a b := by
  refine ⟨?_, ?_, ?_⟩ <;> exact fun _ _ => ecdhe_agree (by decide +kernel) _

theorem ffdhe_agree {D : FFC} [D.Valid] (value a b) : (ffdhe value D).Agree a b ∧ (ffdhe value D).Completes a b := by
  have read (y : GF D.p) : natOfBytesBE (D.byteString y) = y.val := natOfBytesBE_element (K := .prime D.p) y
  have side (a b : Sec1.Interval D.q) : (ffdhe value D).sharedSecret a (D.byteString (D.g ^ b.val)) =
      some (D.byteString (D.g ^ (a.val * b.val))) := by
    have m : FFC.KeyPair.Matches (⟨b, D.g ^ b.val⟩ : D.KeyPair) := rfl
    have := m.interval
    simp only [read]
    rw [if_yes (by simp only [Rfc7919.validate, decide_eq_true_eq] at *; omega), ← FFC.DH_matches a m]
    congr 1
    exact GF.ext (by simp [GF.val_ofNat, Nat.mod_eq_of_lt (GF.val_lt _)])
  exact ⟨(side a b).trans (by rw [mul_comm, ← side b a]), (side a b).trans_ne nofun⟩

/-- The five groups are valid domain parameters. -/
theorem parameters_valid : ∀ G ∈ Rfc7919.groups, ∀ h, (parameters G h).Valid := by
  simp only [Rfc7919.groups, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, nofun⟩ <;> exact fun _ => FFC.valid_of_approved (by decide +kernel +revert)

theorem ffdhe_groups_agree : ∀ G ∈ [ffdhe2048, ffdhe3072, ffdhe4096, ffdhe6144, ffdhe8192], ∀ a b,
    G.Agree a b ∧ G.Completes a b := by
  simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, nofun⟩ <;> exact @ffdhe_agree _ (parameters_valid _ (by simp [Rfc7919.groups]) _) _

section
open Rfc7748 Montgomery

private theorem base {p : ℕ} [NeZero p] [GF.OddPrime p] {M : Montgomery (GF p)} [M.Smooth] (Q : M.Point) {u v}
    (h : Q.1 = some (u, v)) : ∃ P, uCoordinate M P = u ∧ addOrderOf P = addOrderOf Q := by
  refine ⟨Point.equivAffine.symm Q, ?_, AddEquiv.addOrderOf_eq ..⟩
  have this (P) : (Point.equivAffine (M := M) P).1 = some (u, v) → uCoordinate _ P = u := by
    cases P
    exacts [nofun, fun e => congrArg Prod.fst (Option.some.inj e)]
  exact this _ (by rwa [AddEquiv.apply_symm_apply])

/-- A multiple `c m` of the cofactor with `m` between 0 and `2 l` keeps the order `l`, unless `m = l`. -/
private theorem not_dvd {l c m : ℕ} (hl : l.Prime) (hc : 0 < c ∧ c < l) (hm : 0 < m ∧ m < 2 * l ∧ m ≠ l) :
    ¬l ∣ c * m * c := by
  simp only [hl.dvd_mul, Nat.not_dvd_of_pos_of_lt hc.1 hc.2, false_or, or_false]
  rintro ⟨j, rfl⟩
  obtain rfl | rfl | _ : j = 0 ∨ j = 1 ∨ 2 ≤ j := by omega
  exacts [by omega, by omega, by nlinarith]

theorem x25519_agree (a b) : x25519.Agree a b ∧ x25519.Completes a b := by
  simp only [Group.Agree, Group.Completes, sharedSecret25519_comm a b, true_and]
  rw [← sharedSecret25519_comm, publicKey25519]
  intro h
  obtain ⟨P, u, order⟩ : ∃ P : (Montgomery.mk curve25519.A 1).toAffine.Point,
      uCoordinate _ P = decodeUCoordinate25519 base25519 ∧ addOrderOf P = curve25519.order :=
    decode_base.1 ▸ order_curve25519.1 ▸ base curve25519.base rfl
  rw [sharedSecret25519_eq_none one_ne_zero a _ (decodeScalar25519 b • P)
      (by rw [X25519_eq one_ne_zero b _ P u, decode_bytesLE25519]),
    ← mul_nsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero, order] at h
  have : 2 ^ 252 < curve25519.order := by decide +kernel
  have e : decodeScalar25519 b = 8 * (2 ^ 251 + natOfBytesLE b / 8 % 2 ^ 251) := by rw [decodeScalar25519_eq]; omega
  exact not_dvd primes25519.2.1 (by omega) (by omega) (e ▸ h :)

/-- One scalar of X448, four times the order, has the all-zero value as its public key. -/
theorem x448_agree (a b) : x448.Agree a b ∧
    (decodeScalar448 a ≠ 4 * curve448.order → decodeScalar448 b ≠ 4 * curve448.order → x448.Completes a b) := by
  simp only [Group.Agree, Group.Completes, sharedSecret448_comm a b, true_and]
  rw [← sharedSecret448_comm, publicKey448]
  intro ha hb h
  obtain ⟨P, u, order⟩ : ∃ P : (Montgomery.mk curve448.A 1).toAffine.Point,
      uCoordinate _ P = decodeUCoordinate448 base448 ∧ addOrderOf P = curve448.order :=
    decode_base.2 ▸ order_curve448.1 ▸ base curve448.base rfl
  have one : (1 : F448) ≠ 0 := by decide +kernel
  rw [sharedSecret448_eq_none one a _ (decodeScalar448 b • P) (by rw [X448_eq one b _ P u, decode_bytesLE448]) ha,
    ← mul_nsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero, order] at h
  have : 2 ^ 445 < curve448.order := by decide +kernel
  have e : decodeScalar448 b = 4 * (2 ^ 445 + natOfBytesLE b / 4 % 2 ^ 445) := by rw [decodeScalar448_eq]; omega
  exact not_dvd primes448.2.1 (by omega) (by omega) (e ▸ h :)

end

end Standards.Rfc9846
