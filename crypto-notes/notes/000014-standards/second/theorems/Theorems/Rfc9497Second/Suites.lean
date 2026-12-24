import Theorems.Rfc9380.Suites
import Theorems.Rfc9497Second.Agree
import Theorems.Sec1.Conversions
import Theorems.Sp80056a.ECC

/-! The suites of the two texts correspond. The first text refuses to serialize the identity of the NIST curves. -/
namespace Standards.Rfc9497Second.Agree
open Rfc7748 Fips180
set_option exponentiation.threshold 521

private theorem xmd_eq (H n tag x h) : Rfc9380.expand_message_xmd H x.val tag.val n = some (xmd H n tag x h) :=
  (Option.some_get _).symm

private theorem xof_eq (n tag x h) : Rfc9380.expand_message_xof Rfc8032.SHAKE256 x.val tag.val n = some (xof n tag x h) :=
  (Option.some_get _).symm

private theorem fixed_eq (H x h) : Sec1.hash H x.val = some (fixed H x h) := dif_yes (Nat.lt_of_le_of_lt x.property h) ..

private theorem deserialize_eq {S G} [Zero G] [DecidableEq G] {X : Suite S G} (buf : Vector Byte X.Ne) :
    (X.deserializeElement buf).toOption = (X.element? buf).filter (· ≠ 0) := by
  have : first X.Ne buf.toList = buf := by ext; simp
  rw [Suite.deserializeElement, dif_yes (by simp), this]
  rcases X.element? buf with _ | A
  · rfl
  · by_cases c : A = 0 <;> simp [c, Option.filter] <;> rfl

attribute [local irreducible] xmd xof fixed Rfc9380.expand_message_xmd Rfc9380.expand_message_xof natOfBytesLE

namespace ristretto255
open Rfc9496 Rfc9496.ristretto255

instance : SMul Rfc9497.ristretto255.suite.Scalar Rfc9497Second.ristretto255.Element :=
  inferInstanceAs (SMul (GF ristretto255.order) _)

attribute [local irreducible] Encode Decode Equals Derive

private theorem representative {r} (h : Valid edwards25519 r) :
    Valid edwards25519 (ristretto255.representative ⟨Encode r⟩) ∧ Equals r (ristretto255.representative ⟨Encode r⟩) := by
  obtain ⟨s, e, same⟩ := Decode_Encode h
  rw [Rfc9497Second.ristretto255.representative, e]; exact ⟨valid_Decode e, same⟩

private theorem add {r s} (hr : Valid edwards25519 r) (hs : Valid edwards25519 s) :
    (⟨Encode (add r s)⟩ : Rfc9497Second.ristretto255.Element) = ⟨Encode r⟩ + ⟨Encode s⟩ :=
  have ⟨hr', e⟩ := representative hr; have ⟨hs', e'⟩ := representative hs
  congrArg _ ((Encode_eq_iff (hr.add hs) (hr'.add hs')).2 ((group_laws hr hr' hs hs' 0 0).2.2.2.2.2.2.2 e e').1)

theorem suite : Agrees Rfc9497.ristretto255.suite ristretto255.suite (Valid edwards25519) (⟨Encode ·⟩) fun _ => True where
  identifier := rfl
  Ne := rfl
  Ns := rfl
  Nh := rfl
  identity := ⟨valid_generator.1, rfl⟩
  generator := ⟨valid_generator.2, rfl⟩
  add hA hB := ⟨hA.add hB, add hA hB⟩
  mul k _ hA := have ⟨h, e⟩ := representative hA
    ⟨hA.mul _, congrArg _ ((Encode_eq_iff (hA.mul _) (h.mul _)).2 ((group_laws hA h hA h k k).2.2.2.2.2.2.2 e e).2.2)⟩
  left_comm hA hB hC := by
    erw [← add hB hC, ← add hA hC, ← add hA (hB.add hC), ← add hB (hA.add hC)]
    refine congrArg _ ((Encode_eq_iff (hA.add (hB.add hC)) (hB.add (hA.add hC))).2 ?_)
    obtain ⟨P, hP⟩ := hA; obtain ⟨Q, hQ⟩ := hB; obtain ⟨R, hR⟩ := hC
    exact (Equals_iff (hP.add (hQ.add hR)) (hQ.add (hP.add hR))).2 (by rw [add_left_comm])
  equal hA hB := (Encode_eq_iff hA hB).symm.trans ⟨congrArg _, ristretto255.Element.mk.inj⟩
  toGroup tag x := ⟨_, congrArg (Option.bind · _) (xmd_eq SHA512.bytes 64 tag x (by decide)), valid_Derive _, rfl⟩
  toScalar tag x := congrArg (Option.bind · _) (xmd_eq SHA512.bytes 64 tag x (by decide))
  hash x := fixed_eq SHA512.bytes x (by decide)
  serialize _ := rfl
  deserialize buf := by
    change ((Decode buf.toList).bind fun A => Option.bind (guard ¬Equals A identity) fun _ => some A).map _ = _ ∧
      ∀ A ∈ (Decode buf.toList).bind fun A => Option.bind (guard ¬Equals A identity) fun _ => some A, _
    erw [deserialize_eq (X := Rfc9497Second.ristretto255.suite) buf]
    change _ = ((Decode buf.toList).map fun _ => ristretto255.Element.mk buf).filter (· ≠ ⟨Encode identity⟩) ∧ _
    rcases e : Decode buf.toList with _ | A
    · simp; rfl
    · have := Vector.toList_inj.1 (Encode_Decode e)
      have z := Encode_eq_iff (valid_Decode e) valid_generator.1
      by_cases c : Equals A identity <;> simp [c, ← this, z, guard, Option.filter, valid_Decode e] <;> rfl
  serializeScalar _ := rfl
  deserializeScalar _ := rfl

end ristretto255

namespace decaf448
open Rfc9496 Rfc9496.decaf448

instance : SMul Rfc9497.decaf448.suite.Scalar Rfc9497Second.decaf448.Element :=
  inferInstanceAs (SMul (GF decaf448.order) _)

attribute [local irreducible] Encode Decode Equals Derive

private theorem representative {r} (h : Valid edwards448 r) :
    Valid edwards448 (decaf448.representative ⟨Encode r⟩) ∧ Equals r (decaf448.representative ⟨Encode r⟩) := by
  obtain ⟨s, e, same⟩ := Decode_Encode h
  rw [Rfc9497Second.decaf448.representative, e]; exact ⟨valid_Decode e, same⟩

private theorem add {r s} (hr : Valid edwards448 r) (hs : Valid edwards448 s) :
    (⟨Encode (add r s)⟩ : Rfc9497Second.decaf448.Element) = ⟨Encode r⟩ + ⟨Encode s⟩ :=
  have ⟨hr', e⟩ := representative hr; have ⟨hs', e'⟩ := representative hs
  congrArg _ ((Encode_eq_iff (hr.add hs) (hr'.add hs')).2 ((group_laws hr hr' hs hs' 0 0).2.2.2.2.2.2.2 e e').1)

theorem suite : Agrees Rfc9497.decaf448.suite decaf448.suite (Valid edwards448) (⟨Encode ·⟩) fun _ => True where
  identifier := rfl
  Ne := rfl
  Ns := rfl
  Nh := rfl
  identity := ⟨valid_generator.1, rfl⟩
  generator := ⟨valid_generator.2, rfl⟩
  add hA hB := ⟨hA.add hB, add hA hB⟩
  mul k _ hA := have ⟨h, e⟩ := representative hA
    ⟨hA.mul _, congrArg _ ((Encode_eq_iff (hA.mul _) (h.mul _)).2 ((group_laws hA h hA h k k).2.2.2.2.2.2.2 e e).2.2)⟩
  left_comm hA hB hC := by
    erw [← add hB hC, ← add hA hC, ← add hA (hB.add hC), ← add hB (hA.add hC)]
    refine congrArg _ ((Encode_eq_iff (hA.add (hB.add hC)) (hB.add (hA.add hC))).2 ?_)
    obtain ⟨P, hP⟩ := hA; obtain ⟨Q, hQ⟩ := hB; obtain ⟨R, hR⟩ := hC
    exact (Equals_iff (hP.add (hQ.add hR)) (hQ.add (hP.add hR))).2 (by rw [add_left_comm])
  equal hA hB := (Encode_eq_iff hA hB).symm.trans ⟨congrArg _, decaf448.Element.mk.inj⟩
  toGroup tag x := ⟨_, congrArg (Option.bind · _) (xof_eq 112 tag x (by decide)), valid_Derive _, rfl⟩
  toScalar tag x := congrArg (Option.bind · _) (xof_eq 64 tag x (by decide))
  hash x := rfl
  serialize _ := rfl
  deserialize buf := by
    change ((Decode buf.toList).bind fun A => Option.bind (guard ¬Equals A identity) fun _ => some A).map _ = _ ∧
      ∀ A ∈ (Decode buf.toList).bind fun A => Option.bind (guard ¬Equals A identity) fun _ => some A, _
    erw [deserialize_eq (X := Rfc9497Second.decaf448.suite) buf]
    change _ = ((Decode buf.toList).map fun _ => decaf448.Element.mk buf).filter (· ≠ ⟨Encode identity⟩) ∧ _
    rcases e : Decode buf.toList with _ | A
    · simp; rfl
    · have := Vector.toList_inj.1 (Encode_Decode e)
      have z := Encode_eq_iff (valid_Decode e) valid_generator.1
      by_cases c : Equals A identity <;> simp [c, ← this, z, guard, Option.filter, valid_Decode e] <;> rfl
  serializeScalar _ := rfl
  deserializeScalar _ := rfl

end decaf448

section
open Curve.Point
variable {q : ℕ} [NeZero q] [GF.OddPrime q] {T : Domain (.prime q)} [v : T.Valid] {order : ℕ} [NeZero order]

theorem nist {name : String} {H toCurve L Ne Ns total h sizes} (fits) (h')
    (lands : ∀ tag x P, toCurve.encode tag x = some P → T.OnCurve P) :
    Agrees (Rfc9497.weierstrassSuite name T order toCurve L H Ne Ns h')
      (nistSuite T order ((literal name).within fits) H toCurve L Ne Ns total h sizes) T.OnCurve Points.mk (· ≠ 0) where
  identifier := rfl
  Ne := rfl
  Ns := rfl
  Nh := rfl
  identity := ⟨trivial, rfl⟩
  generator := ⟨v.onCurve, rfl⟩
  add hA hB := ⟨(val_add (⟨_, hA⟩ : T.Point) ⟨_, hB⟩).subst ((⟨_, hA⟩ : T.Point) + ⟨_, hB⟩).2, rfl⟩
  mul k _ hA := ⟨(val_nsmul k.val (⟨_, hA⟩ : T.Point)).subst (k.val • (⟨_, hA⟩ : T.Point)).2, rfl⟩
  left_comm hA hB hC := congrArg (Points.mk ·.1) (add_left_comm (⟨_, hA⟩ : T.Point) ⟨_, hB⟩ ⟨_, hC⟩)
  equal {A B : Point (.prime q)} _ _ := (decide_eq_true_iff (p := A = B)).trans ⟨congrArg _, Points.mk.inj⟩
  toGroup tag x := ⟨_, (Option.some_get (total tag x)).symm, lands _ _ _ (Option.some_get _).symm, rfl⟩
  toScalar tag x := by
    have := xmd_eq H (1 * 1 * L) tag x (by simpa using h)
    change (Rfc9380.hash_to_field (GF order) tag.val L _ x.val 1).map (·[0]) = some (GF.ofNat _ (natOfBytesBE (xmd H L tag x h)))
    simp only [Rfc9380.hash_to_field, this, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
      Vector.getElem_ofFn]
    refine congrArg (some <| GF.ofNat _ <| natOfBytesBE ·) ?_
    have (n) (e : n = L) (h') : (xmd H n tag x h').toList.take L = xmd H L tag x h := by
      subst e; exact List.take_of_length_le (by simp)
    simpa [Rfc9380.substr] using this _ (by omega) _
  hash x := fixed_eq H x (by omega)
  serialize {A} _ := by
    rcases A with _ | A
    · rfl
    · have := Sec1.length_pointToOctets true (some A)
      exact congrArg some (List.take_of_length_le (by simp [this, h'.1]))
  deserialize buf := by
    erw [deserialize_eq (X := nistSuite T order ((literal name).within fits) H toCurve L Ne Ns total h sizes) buf]
    change ((Sec1.octetsToPoint T.toCurve buf.toList).bind fun A =>
        (Sp80056a.ECC.partialValidation T A.val).bind fun Q => some (some Q)).map _ =
      ((Sec1.octetsToPoint T.toCurve buf.toList).bind fun A =>
        (Sp80056a.ECC.partialValidation T A.val).bind fun Q => some (Points.mk (some Q))).filter (· ≠ ⟨none⟩) ∧
      ∀ A ∈ (Sec1.octetsToPoint T.toCurve buf.toList).bind fun A =>
        (Sp80056a.ECC.partialValidation T A.val).bind fun Q => some (some Q), _
    rcases Sec1.octetsToPoint .. with _ | A; · simp
    rcases e : Sp80056a.ECC.partialValidation T A.val with _ | Q; · simp [e]
    simpa [e, Option.filter] using ((Sp80056a.ECC.partialValidation_eq_some_iff T).1 e).2
  serializeScalar s := by obtain ⟨-, rfl⟩ := h'; rfl
  deserializeScalar _ := rfl

/-- A multiple is the identity only if the scalar is zero or the point is the identity. -/
theorem smul_ne_zero (one : T.h = 1) {k : GF T.n} {P} (hP : T.OnCurve P) (hk : k ≠ 0) (n : Points.mk P ≠ (0 : Points T)) :
    k • Points.mk P ≠ (0 : Points T) := fun e => by
  have := Fact.mk v.prime
  have kill := card_nsmul_eq_zero' (x := (⟨P, hP⟩ : T.Point))
  rw [v.card, one, one_mul] at kill
  have order := addOrderOf_eq_prime kill fun e => n (congrArg (Points.mk ·.1) e)
  have := addOrderOf_dvd_of_nsmul_eq_zero (val_eq_none.1 ((val_nsmul k.val ⟨P, hP⟩).trans (Points.mk.inj e)))
  rw [order] at this
  exact hk (GF.ext ((Nat.eq_zero_of_dvd_of_lt this k.val_lt).trans (Nat.zero_mod _).symm))

end

instance : SMul Rfc9497.P256.suite.Scalar (Points Sp800186.P256) := inferInstanceAs (SMul (GF P256.order) _)

theorem P256.suite : Agrees Rfc9497.P256.suite P256.suite Sp800186.P256.OnCurve Points.mk (· ≠ 0) :=
  nist _ _ fun _ _ _ e => Rfc9380.curves_eq.1.subst (motive := fun E => Weierstrass.OnCurve E _) (Rfc9380.P256.lands _ (.head _) _ _ _ e).1

instance : SMul Rfc9497.P384.suite.Scalar (Points Sp800186.P384) := inferInstanceAs (SMul (GF P384.order) _)

theorem P384.suite : Agrees Rfc9497.P384.suite P384.suite Sp800186.P384.OnCurve Points.mk (· ≠ 0) :=
  nist _ _ fun _ _ _ e => Rfc9380.curves_eq.2.1.subst (motive := fun E => Weierstrass.OnCurve E _) (Rfc9380.P384.lands _ (.head _) _ _ _ e).1

instance : SMul Rfc9497.P521.suite.Scalar (Points Sp800186.P521) := inferInstanceAs (SMul (GF P521.order) _)

theorem P521.suite : Agrees Rfc9497.P521.suite P521.suite Sp800186.P521.OnCurve Points.mk (· ≠ 0) :=
  nist _ _ fun _ _ _ e => Rfc9380.curves_eq.2.2.1.subst (motive := fun E => Weierstrass.OnCurve E _) (Rfc9380.P521.lands _ (.head _) _ _ _ e).1

theorem orders : Rfc9497.ristretto255.Order = ristretto255.order ∧ Rfc9497.decaf448.Order = decaf448.order ∧
    Rfc9497.P256.Order = P256.order ∧ Rfc9497.P384.Order = P384.order ∧ Rfc9497.P521.Order = P521.order :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The two readings of 4.3. -/
theorem identity : Rfc9497.P256.suite.SerializeElement none = none ∧ (Rfc9497Second.P256.suite.serializeElement 0).val = [0] :=
  ⟨rfl, rfl⟩

end Standards.Rfc9497Second.Agree
