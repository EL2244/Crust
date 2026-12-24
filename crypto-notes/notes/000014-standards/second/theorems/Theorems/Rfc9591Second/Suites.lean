import Theorems.Rfc9591Second.Agree

/-! The five ciphersuites of the two texts of RFC 9591 are linked, so that `Agree` applies to them. -/
set_option exponentiation.threshold 1000

namespace Standards.Rfc9591Second.Agree
open Rfc9591 Rfc7748 Mathematics Edwards Rfc9591Second.Group

/-- `C` has the scalars and hash functions of `S`, and its elements correspond to those of `S`. -/
def Linked (S : Suite) (C : Ciphersuite) : Prop := GF.OddPrime S.p ∧ ∃ X, C = ciphersuite S X ∧ Nonempty (Link S X)

/-- A link from a relation between representations that the operations respect. -/
theorem link {S : Suite} (prime : GF.OddPrime S.p) {X : Elements S} {C log'} (e : C = ciphersuite S X)
    (h : C.Lawful log') (R : S.Element → X.Element → Prop)
    (I : R S.I X.Identity) (B : R S.B X.B) (add : ∀ {A A' C C'}, R A A' → R C C' → R (S.add A C) (X.add A' C'))
    (times : ∀ {A A'} (k : S.Scalar), R A A' → R (S.times k.val A) (X.ScalarMult A' k))
    (name : ∀ {A A'}, R A A' → S.name A = X.SerializeElement A')
    (named : ∀ buf, Option.Rel R (S.named buf) (X.DeserializeElement buf)) : Linked S C := by
  subst e
  refine ⟨prime, X, rfl, ⟨⟨fun A a => ∃ A', R A A' ∧ log' A' a, log',
    ⟨⟨_, I, h.identity⟩, ⟨_, B, h.base⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, h, ?_⟩⟩⟩
  · rintro _ _ _ _ ⟨_, r, l⟩ ⟨_, r', l'⟩; exact ⟨_, add r r', h.add l l'⟩
  · rintro _ _ k ⟨_, r, l⟩; exact ⟨_, times k r, h.mul k l⟩
  · rintro _ _ ⟨_, r, l⟩; exact name r ▸ h.serialize_eq_none l
  · rintro _ _ _ _ ⟨_, r, l⟩ ⟨_, r', l'⟩; exact name r ▸ name r' ▸ h.canonical l l'
  · intro buf A e
    have := e ▸ named buf
    generalize e' : X.DeserializeElement buf = b at this
    obtain ⟨r⟩ := this
    obtain ⟨⟨a, l⟩, s⟩ := h.deserialize e'
    exact ⟨(name r).trans s, a, _, r, l⟩
  · rintro buf _ _ ⟨_, r, l⟩ e
    obtain ⟨A', e', -⟩ := h.deserialize_serialize l ((name r).symm.trans e)
    have := (show X.DeserializeElement buf = some A' from e') ▸ named buf
    generalize S.named buf = b at this
    cases this; rfl
  · rintro _ _ _ ⟨_, r, l⟩ l'; exact (name r).trans ((h.canonical l l').2 rfl)

private theorem eq_ciphersuite {S : Suite} {X : Elements S} {s d H1 H2 H3 H4 H5} (es : s = serializeScalar)
    (ed : d = fun buf => GF.ofNat? S.p (S.endian.number buf.toList)) (e1 : H1 = S.toScalar .rho)
    (e2 : H2 = S.toScalar .chal) (e3 : H3 = S.toScalar .nonce)
    (e4 : H4 = fun m => S.H (S.contextString ++ Rfc8032.ascii "msg" ++ m))
    (e5 : H5 = fun m => S.H (S.contextString ++ Rfc8032.ascii "com" ++ m)) :
    { ciphersuite S X with SerializeScalar := s, DeserializeScalar := d, H1, H2, H3, H4, H5 } = ciphersuite S X := by
  subst_vars
  simp [ciphersuite, deserializeScalar, Suite.scalar, Suite.digest]

/-! ## Edwards curves -/

section
variable {q : ℕ} [NeZero q] [GF.OddPrime q] {E : Edwards (GF q)} [E.Complete]

/-- Extended and affine coordinates of one point. -/
private def Coordinates (E : Edwards (GF q)) [E.Complete] (A : Extended (GF q)) (A' : GF q × GF q) : Prop :=
  ∃ P : E.Point, Represents A P ∧ A' = P.1

private theorem named_edwards {p : ℕ} {mul : ℕ → GF q × GF q → GF q × GF q}
    (hmul : ∀ k (P : E.Point), mul k P.1 = (k • P).1) {x : Option (GF q × GF q)}
    (on : ∀ P, x = some P → E.OnCurve P) : Option.Rel (Coordinates E)
      ((x.map .ofAffine).filter fun A => A.toAffine ≠ (0, 1) ∧ (E.mulExtended p A).toAffine = (0, 1))
      (x.bind fun A => Option.bind (guard (A ≠ (0, 1) ∧ mul p A = (0, 1))) fun _ => some A) := by
  rcases x with _ | P
  · exact .none
  have r := Represents.ofAffine (E := E) ⟨P, on P rfl⟩
  simp only [Option.map_some, Option.filter_some, r.toAffine, (r.mul p).toAffine, Option.bind_some, guard,
    ← hmul, decide_eq_true_eq]
  split
  exacts [.some ⟨_, r, rfl⟩, .none]

/-- The combination in `Suite.verify` and the equation of RFC 8032, in a group of order `c l`. -/
private theorem equation {c l : ℕ} [NeZero l] (card : Nat.card E.Point = c * l) (B R A : E.Point)
    (z : GF l) (k : ℕ) {n} {x : Vector Byte n} : (if (E.mulExtended c (([(z, Extended.ofAffine B.1), (-1, .ofAffine R.1),
      (-GF.ofNat l k, .ofAffine A.1)].map fun (k, A) => E.mulExtended k.val A).foldr E.addExtended
        (.ofAffine (0, 1)))).toAffine = (0, 1) then none else some x) = none ↔ c • z.val • B = c • R + c • k • A := by
  have r := (((Represents.ofAffine B).mul z.val).add (((Represents.ofAffine R).mul (-1 : GF l).val).add
    (((Represents.ofAffine A).mul (-GF.ofNat l k).val).add (.ofAffine 0)))).mul c
  refine .trans (by
      simp only [ite_eq_left_iff, reduceCtorEq, imp_false, not_not]
      exact r.toAffine ▸ (Subtype.ext_iff (a2 := (0 : E.Point))).symm)
    (?_ : c • (z.val • B + ((-1 : GF l).val • R + ((-GF.ofNat l k).val • A + 0))) = 0 ↔ _)
  have neg (k : ℕ) (P : E.Point) : c • (-GF.ofNat l k).val • P = -(c • k • P) := by
    obtain ⟨m, e⟩ : l ∣ (-GF.ofNat l k).val + k := (ZMod.natCast_eq_zero_iff ..).1 (by
      rw [Nat.cast_add, ← GF.toZMod, GF.toZMod_neg, GF.toZMod_ofNat, neg_add_cancel])
    rw [eq_neg_iff_add_eq_zero, ← nsmul_add, ← add_nsmul, e, ← mul_nsmul', ← mul_assoc, ← card, mul_nsmul,
      card_nsmul_eq_zero', nsmul_zero]
  have := neg 1 R
  rw [one_nsmul] at this
  rw [add_zero, nsmul_add, nsmul_add, neg, show (-1 : GF l) = -GF.ofNat l 1 from rfl, this, ← neg_add, add_neg_eq_zero]

end

theorem Ed25519 : Linked Ed25519 Ed25519.suite := by
  let X : Elements Rfc9591Second.Ed25519 := { Ed25519.group with }
  have e : Ed25519.suite = ciphersuite _ X := eq_ciphersuite (X := X) rfl rfl rfl rfl rfl rfl rfl
  refine link (inferInstanceAs (GF.OddPrime Ed25519.suite.Order)) e Ed25519.lawful
    (Coordinates edwards25519) ⟨0, .ofAffine 0, rfl⟩
    ⟨_, .ofAffine edwards25519.base, rfl⟩ ?_ ?_ ?_ fun buf => named_edwards Rfc8032.Ed25519.mul_eq
      fun _ e => (Rfc8032.Ed25519.decode_eq_some.1 e).1
  · rintro _ _ _ _ ⟨P, r, rfl⟩ ⟨Q, s, rfl⟩; exact ⟨P + Q, r.add s, rfl⟩
  · rintro _ _ k ⟨P, r, rfl⟩; exact ⟨_, r.mul _, Rfc8032.Ed25519.mul_eq ..⟩
  · rintro _ _ ⟨P, r, rfl⟩; exact r.toAffine ▸ rfl

theorem Ed448 : Linked Ed448 Ed448.suite := by
  let X : Elements Rfc9591Second.Ed448 := { Ed448.group with }
  have e : Ed448.suite = ciphersuite _ X := eq_ciphersuite (X := X) rfl rfl rfl rfl rfl rfl rfl
  refine link (inferInstanceAs (GF.OddPrime Ed448.suite.Order)) e Ed448.lawful
    (Coordinates edwards448) ⟨0, .ofAffine 0, rfl⟩
    ⟨_, .ofAffine edwards448.base, rfl⟩ ?_ ?_ ?_ fun buf => named_edwards Rfc8032.Ed448.mul_eq
      fun _ e => (Rfc8032.Ed448.decode_eq_some.1 e).1
  · rintro _ _ _ _ ⟨P, r, rfl⟩ ⟨Q, s, rfl⟩; exact ⟨P + Q, r.add s, rfl⟩
  · rintro _ _ k ⟨P, r, rfl⟩; exact ⟨_, r.mul _, Rfc8032.Ed448.mul_eq ..⟩
  · rintro _ _ ⟨P, r, rfl⟩; exact r.toAffine ▸ rfl

open Rfc9496 Rfc9496.ristretto255 in
theorem ristretto255 : Linked ristretto255 ristretto255.suite := by
  let X : Elements Rfc9591Second.ristretto255 := { ristretto255.group with }
  have e : ristretto255.suite = ciphersuite _ X := eq_ciphersuite (X := X) rfl rfl rfl rfl rfl rfl rfl
  have zero {A} (h : Valid edwards25519 A) : Encode A = .replicate 32 0 ↔ Equals A ristretto255.identity := by
    rw [← Encode_eq_iff h valid_generator.1, show Encode ristretto255.identity = .replicate 32 0 by decide +kernel]
  refine link (inferInstanceAs (GF.OddPrime ristretto255.suite.Order)) e ristretto255.lawful
    (fun A A' => Valid edwards25519 A ∧ A' = A) ⟨valid_generator.1, rfl⟩
    ⟨valid_generator.2, rfl⟩ ?_ ?_ ?_ fun (buf : Vector Byte 32) => ?_
  · rintro _ _ _ _ ⟨h, rfl⟩ ⟨h', rfl⟩; exact ⟨h.add h', rfl⟩
  · rintro _ _ k ⟨h, rfl⟩; exact ⟨h.mul _, rfl⟩
  · rintro _ A ⟨h, rfl⟩
    simp only [Rfc9591Second.ristretto255, X, ristretto255.group, Option.filter_some, ne_eq, zero h,
      decide_eq_true_eq, ite_not]
  · change Option.Rel _ (if buf = .replicate 32 0 then none else Decode buf.toList)
      ((Decode buf.toList).bind fun A => Option.bind (guard ¬Equals A ristretto255.identity) fun _ => some A)
    rcases d : Decode buf.toList with _ | A
    · rw [ite_self]; exact .none
    simp only [Option.bind_some, guard, ← zero (valid_Decode d), Vector.toList_inj.1 (Encode_Decode d), ite_not]
    split
    exacts [.none, .some ⟨valid_Decode d, rfl⟩]

/-! ## Weierstrass curves -/

private theorem weierstrass {q : ℕ} [NeZero q] [GF.OddPrime q] (D : Domain (.prime q)) [D.Valid] (one : D.h = 1)
    (context sizes sizes') : Linked (weierstrass D D.n context sizes) (weierstrassSuite D D.n context sizes') := by
  let X : Elements (Rfc9591Second.weierstrass D D.n context sizes) := { weierstrassGroup D D.n sizes' with }
  have hash (u : Bytes) : (fun m => (Rfc9380.hash_to_field (GF D.n) u 48
      (Rfc9380.expand_message_xmd Fips180.SHA256.bytes) m 1).map (·[0])) =
      fun m => (Rfc9380.expand_message_xmd Fips180.SHA256.bytes m u 48).map fun h => .ofNat D.n (natOfBytesBE h) := by
    funext m
    simp only [Rfc9380.hash_to_field]
    rcases Rfc9380.expand_message_xmd .. with _ | h
    · rfl
    · simp [Rfc9380.substr, Rfc9380.ofVector, Rfc8017.OS2IP, List.take_of_length_le]
  have e : weierstrassSuite D D.n context sizes' = ciphersuite _ X := by
    refine eq_ciphersuite (X := X) (funext fun s => Sec1.octetsToInteger_injective ?_) rfl (hash _) (hash _) (hash _) rfl rfl
    exact (Sec1.octetsToInteger_elementToOctets (K := .prime D.n) s).trans
      (natOfBytesBE_bytesBE (n := 32) (.ofNatLT (GF.val s) ((GF.val_lt s).trans_le sizes.2))).symm
  refine link (inferInstanceAs (GF.OddPrime D.n)) e (weierstrassGroup_lawful D one sizes') Eq rfl rfl ?_ ?_ ?_
    fun (buf : Vector Byte 33) => ?_
  · rintro _ _ _ _ rfl rfl; rfl
  · rintro _ _ _ rfl; rfl
  · rintro (_ | _) _ rfl <;> rfl
  · change Option.Rel _ ((Sec1.octetsToPoint D.toCurve buf.toList).filter _)
      ((Sec1.octetsToPoint D.toCurve buf.toList).bind fun A =>
        Option.bind (guard (Sec1.validatePublicKey D A.val)) fun _ => some A)
    rcases Sec1.octetsToPoint .. with _ | A
    · exact .none
    simp only [Option.filter_some, Option.bind_some, guard, validation_of_order D one]
    split
    exacts [.some rfl, .none]

theorem P256 : Linked P256 P256.suite := weierstrass Sp800186.P256 rfl ..

theorem secp256k1 : Linked secp256k1 secp256k1.suite := weierstrass Sp800186.secp256k1 rfl ..

/-! ## Verification -/

/-- The condition of `decodeSignature` holds for 6.2, 6.4 and 6.5. -/
theorem prime : ∀ S ∈ [Rfc9591Second.ristretto255, Rfc9591Second.P256, Rfc9591Second.secp256k1],
    S.point = S.named ∧ S.cofactor = 1 := by
  simp only [List.forall_mem_cons]; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, nofun⟩

private theorem verify_cases {S : Suite} {PK msg} {sig : Vector Byte (S.Ne + S.Ns)} {x y w c}
    (hR : S.point (first S.Ne sig.toList) = x) (hA : S.point PK = y)
    (hz : deserializeScalar (sig.toList.drop S.Ne) = orError .malformed w)
    (hc : S.challengeOf (first S.Ne sig.toList) PK msg = .ok c) {b : Bool}
    (invalid : x = none ∨ y = none ∨ w = none → b = false) (valid : ∀ R ∈ x, ∀ A ∈ y, ∀ z ∈ w,
      S.name (S.times S.cofactor (Sum.value [(z, S.B), (-1, R), (-c, A)])) = none ↔ b) :
    S.verify PK msg sig = .ok b := by
  simp only [Suite.verify, hR, hA, hz, hc]
  cases x <;> cases y <;> cases w <;> try exact invalid (by simp) ▸ rfl
  exact congrArg Except.ok (Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (valid _ rfl _ rfl _ rfl)))

open Rfc8032.Ed25519 in
theorem Ed25519.verify (PK : Vector Byte 32) (msg) (sig : Vector Byte 64) (h) :
    Rfc9591Second.Ed25519.verify PK msg sig = .ok (Ed25519.verify msg sig PK h) := by
  have hz : deserializeScalar (G := Rfc9591Second.Ed25519.toGroup) (sig.toList.drop 32) =
      orError .malformed (GF.ofNat? L (natOfBytesLE (first 32 (sig.toList.drop 32)).toList)) := by
    rw [toList_first, List.take_of_length_le (by simp)]; exact if_yes (by simp; rfl) ..
  have hc (R : Vector Byte 32) :
      Rfc9591Second.Ed25519.challengeOf R PK msg = .ok (.ofNat L (challenge .Ed25519 R PK msg h)) := by
    have : 32 + (32 + msg.length) < Fips180.SHA512.bytes.max := by change _ < 2 ^ 125; omega
    simp [Suite.challengeOf, Suite.scalar, Rfc9591Second.Ed25519, reduced, within, this, orError, challenge, Scheme.H,
      Scheme.dom2, Scheme.PH]; rfl
  refine verify_cases (S := Rfc9591Second.Ed25519) (x := (decode (first 32 sig.toList)).map .ofAffine)
    (y := (decode PK).map .ofAffine) rfl rfl hz (hc _) ?_ ?_ <;>
    simp only [Rfc9591.Ed25519.verify, Rfc8032.Ed25519.verify]
  · rintro (e | e | e) <;> (try replace e := Option.map_eq_none_iff.1 e) <;> simp only [e] <;>
      repeat first | rfl | split
  intro _ hR _ hA z (ez : GF.ofNat? L _ = some z)
  obtain ⟨⟨R, eR, rfl⟩, A, eA, rfl⟩ := And.intro (Option.map_eq_some_iff.1 hR) (Option.map_eq_some_iff.1 hA)
  obtain ⟨R, rfl⟩ : ∃ P : edwards25519.Point, P.1 = R := ⟨⟨R, (decode_eq_some.1 eR).1⟩, rfl⟩
  obtain ⟨A, rfl⟩ : ∃ P : edwards25519.Point, P.1 = A := ⟨⟨A, (decode_eq_some.1 eA).1⟩, rfl⟩
  simp only [eR, eA, ez, Id.run, pure, decide_eq_true_eq, mul_eq]
  exact (equation (c := 8) (l := L) order_edwards25519.2 edwards25519.base R A z _).trans (Subtype.ext_iff.trans
    (Eq.congr_left ((mul_eq 8 _).symm.trans (congrArg (mul 8) (mul_eq _ edwards25519.base).symm))))

open Rfc8032.Ed448 in
theorem Ed448.verify (PK : Vector Byte 57) (msg) (sig : Vector Byte 114) :
    Rfc9591Second.Ed448.verify PK msg sig = .ok (Ed448.verify msg sig PK) := by
  have hz : deserializeScalar (G := Rfc9591Second.Ed448.toGroup) (sig.toList.drop 57) =
      orError .malformed (GF.ofNat? L (natOfBytesLE (first 57 (sig.toList.drop 57)).toList)) := by
    rw [toList_first, List.take_of_length_le (by simp)]; exact if_yes (by simp; rfl) ..
  have hc (R : Vector Byte 57) :
      Rfc9591Second.Ed448.challengeOf R PK msg = .ok (.ofNat L (challenge (.Ed448 ⟨[], by decide⟩) R PK msg)) := by
    simp [Suite.challengeOf, Suite.scalar, Rfc9591Second.Ed448, reduced, orError, challenge, Scheme.H, Scheme.dom4,
      Rfc8032.dom4, Rfc8032.OCTET, Scheme.PH]; rfl
  refine verify_cases (S := Rfc9591Second.Ed448) (x := (decode (first 57 sig.toList)).map .ofAffine)
    (y := (decode PK).map .ofAffine) rfl rfl hz (hc _) ?_ ?_ <;>
    simp only [Rfc9591.Ed448.verify, Rfc8032.Ed448.verify]
  · rintro (e | e | e) <;> (try replace e := Option.map_eq_none_iff.1 e) <;> simp only [e] <;>
      repeat first | rfl | split
  intro _ hR _ hA z (ez : GF.ofNat? L _ = some z)
  obtain ⟨⟨R, eR, rfl⟩, A, eA, rfl⟩ := And.intro (Option.map_eq_some_iff.1 hR) (Option.map_eq_some_iff.1 hA)
  obtain ⟨R, rfl⟩ : ∃ P : edwards448.Point, P.1 = R := ⟨⟨R, (decode_eq_some.1 eR).1⟩, rfl⟩
  obtain ⟨A, rfl⟩ : ∃ P : edwards448.Point, P.1 = A := ⟨⟨A, (decode_eq_some.1 eA).1⟩, rfl⟩
  simp only [eR, eA, ez, Id.run, pure, decide_eq_true_eq, mul_eq]
  exact (equation (c := 4) (l := L) order_edwards448.2 edwards448.base R A z _).trans (Subtype.ext_iff.trans
    (Eq.congr_left ((mul_eq 4 _).symm.trans (congrArg (mul 4) (mul_eq _ edwards448.base).symm))))

end Standards.Rfc9591Second.Agree
