import Theorems.Rfc9380.Cofactor
import Theorems.Rfc9380.Elligator
import Theorems.Rfc9380.Expand
import Theorems.Rfc9380.Parameters
import Theorems.Rfc9496

/-! Sections 3, 7 and 8, B and C: each encoding gives a point of the group `G`. -/
namespace Standards.Rfc9380
open Rfc7748
set_option exponentiation.threshold 521
variable {p m : ℕ} [NeZero p] {F Point : Type} [Basis F p m]

/-- 3: the results are points of the curve that `r` takes to the identity. -/
def Suite.Lands (S : Suite F Point) (OnCurve : Point → Prop) (identity : Point) (r : ℕ) : Prop :=
  ∀ DST msg P, S.encode DST msg = some P → OnCurve P ∧ S.E.mul r P = identity

/-- 3, 7: it is enough that the mapping lands on the curve, and that `r h_eff` takes all points to the identity. -/
private theorem lands_of {RO : Suite F Point} {ID : Bytes} {OnCurve : Point → Prop} [AddCommGroup {P // OnCurve P}] {r : ℕ}
    (add : ∀ P Q : {P // OnCurve P}, (P + Q).1 = RO.E.add P.1 Q.1)
    (mul : ∀ (k : ℕ) (P : {P // OnCurve P}), (k • P).1 = RO.E.mul k P.1)
    (f : ∀ u, OnCurve (RO.f u)) (clear : ∀ P : {P // OnCurve P}, r • RO.h_eff • P = 0) :
    ∀ S ∈ [RO, { RO with ID, encoding := .encode_to_curve }], S.Lands OnCurve (0 : {P // OnCurve P}).1 r := by
  intro S hS DST msg P e
  obtain ⟨e₁, e₂, e₃⟩ : S.E = RO.E ∧ S.f = RO.f ∧ S.h_eff = RO.h_eff := by
    obtain rfl | rfl := List.mem_pair.1 hS <;> exact ⟨rfl, rfl, rfl⟩
  suffices ∃ Q : {P // OnCurve P}, RO.E.mul RO.h_eff Q.1 = P by
    obtain ⟨Q, rfl⟩ := this
    rw [e₁, ← mul, ← mul, clear]; exact ⟨Subtype.property _, rfl⟩
  simp only [Suite.encode, e₁, e₂, e₃] at e
  split at e <;> obtain ⟨u, -, e⟩ := Option.bind_eq_some_iff.1 e
  · exact ⟨⟨_, f u[0]⟩ + ⟨_, f u[1]⟩, by rw [add]; exact Option.some.inj e⟩
  · exact ⟨⟨_, f u[0]⟩, Option.some.inj e⟩

private theorem clear {G : Type} [AddCommGroup G] {h r : ℕ} (e : Nat.card G = h * r) (P : G) : r • h • P = 0 := by
  rw [← mul_nsmul, ← e, card_nsmul_eq_zero']

/-- 3: an encoding fails just if `expand_message` does. -/
theorem isSome_encode (S : Suite F Point) (DST msg : Bytes) : (S.encode DST msg).isSome =
    (S.expand_message msg DST ((match S.encoding with | .hash_to_curve => 2 | .encode_to_curve => 1) * m * S.L)).isSome := by
  rw [← isSome_hash_to_field (F := F), Suite.encode]
  cases S.encoding <;> simp only [hash_to_curve, encode_to_curve] <;> cases hash_to_field F _ _ _ _ _ <;> rfl

attribute [local irreducible] map_to_curve_simple_swu map_to_curve_simple_swu_AB0 IsogenyMap.iso_map

private theorem card {p : ℕ} [NeZero p] [GF.OddPrime p] {E : Weierstrass (GF p)} {D : Domain (.prime p)} [h : D.Valid]
    (e : E = D.weierstrass) (one : D.h = 1) : Nat.card E.Point = 1 * D.n := e ▸ one ▸ h.card

instance : P256.E.Smooth := ⟨by decide +kernel, by decide +kernel⟩

/-- 8.2. -/
theorem P256.lands : ∀ S ∈ [P256_XMD_SHA256_SSWU_RO, P256_XMD_SHA256_SSWU_NU], S.Lands E.OnCurve none Sp800186.P256.n :=
  lands_of Weierstrass.Point.val_add Weierstrass.Point.val_nsmul
    (sswu_onCurve recommended.criteria (isSqrt_ts_ct _)) (clear (card curves_eq.1 rfl))

instance : P384.E.Smooth := ⟨by decide +kernel, by decide +kernel⟩

/-- 8.3. -/
theorem P384.lands : ∀ S ∈ [P384_XMD_SHA384_SSWU_RO, P384_XMD_SHA384_SSWU_NU], S.Lands E.OnCurve none Sp800186.P384.n :=
  lands_of Weierstrass.Point.val_add Weierstrass.Point.val_nsmul
    (sswu_onCurve recommended.criteria (isSqrt_ts_ct _)) (clear (card curves_eq.2.1 rfl))

instance : P521.E.Smooth := ⟨by decide +kernel, by decide +kernel⟩

/-- 8.4. -/
theorem P521.lands : ∀ S ∈ [P521_XMD_SHA512_SSWU_RO, P521_XMD_SHA512_SSWU_NU], S.Lands E.OnCurve none Sp800186.P521.n :=
  lands_of Weierstrass.Point.val_add Weierstrass.Point.val_nsmul
    (sswu_onCurve recommended.criteria (isSqrt_ts_ct _)) (clear (card curves_eq.2.2.1 rfl))

/-- 8.5. -/
theorem curve25519.lands : ∀ S ∈ [curve25519_XMD_SHA512_ELL2_RO, curve25519_XMD_SHA512_ELL2_NU],
    S.Lands curve25519.OnCurve none curve25519.order :=
  lands_of (fun _ _ => rfl) Montgomery.Point.val_nsmul
    (elligator2_onCurve elligator2 (isSqrt_ts_ct _)) (clear order_curve25519.2)

instance : edwards25519.E.Complete := curves_eq.2.2.2.2.2.1 ▸ inferInstance

theorem edwards25519.lands : ∀ S ∈ [edwards25519_XMD_SHA512_ELL2_RO, edwards25519_XMD_SHA512_ELL2_NU],
    S.Lands E.OnCurve (0, 1) edwards25519.order :=
  lands_of Edwards.Point.val_add Edwards.Point.val_nsmul
    (elligator2_edwards_onCurve (J := curve25519.A) (K := curve25519.B) curve25519.elligator2 (isSqrt_ts_ct _)
      fun _ => rational_map_onCurve :)
    (clear (curves_eq.2.2.2.2.2.1 ▸ order_edwards25519.2))

/-- 8.6. -/
theorem curve448.lands : ∀ S ∈ [curve448_XOF_SHAKE256_ELL2_RO, curve448_XOF_SHAKE256_ELL2_NU],
    S.Lands curve448.OnCurve none curve448.order :=
  lands_of (fun _ _ => rfl) Montgomery.Point.val_nsmul
    (elligator2_onCurve elligator2 (isSqrt_ts_ct _)) (clear order_curve448.2)

theorem edwards448.lands : ∀ S ∈ [edwards448_XOF_SHAKE256_ELL2_RO, edwards448_XOF_SHAKE256_ELL2_NU],
    S.Lands edwards448.OnCurve (0, 1) edwards448.order :=
  lands_of Edwards.Point.val_add Edwards.Point.val_nsmul
    (elligator2_edwards_onCurve (J := curve448.A) (K := curve448.B) curve448.elligator2 (isSqrt_ts_ct _)
      fun _ => rational_map_onCurve :)
    (clear order_edwards448.2)

/-- 8.7. -/
theorem secp256k1.lands : ∀ S ∈ [secp256k1_XMD_SHA256_SSWU_RO, secp256k1_XMD_SHA256_SSWU_NU], S.Lands E.OnCurve none Sp800186.secp256k1.n :=
  lands_of Weierstrass.Point.val_add Weierstrass.Point.val_nsmul
    (sswu_AB0_onCurve recommended.criteria (isSqrt_ts_ct _) iso_map_onCurve) (clear (card curves_eq.2.2.2.1 rfl))

/-- 8.8.1. -/
theorem BLS12381G1.lands : ∀ S ∈ [BLS12381G1_XMD_SHA256_SSWU_RO, BLS12381G1_XMD_SHA256_SSWU_NU],
    S.Lands E.OnCurve none BLS12381.r :=
  lands_of Weierstrass.Point.val_add Weierstrass.Point.val_nsmul
    (sswu_AB0_onCurve recommended.criteria (isSqrt_ts_ct _) iso_map_onCurve :) clear

/-- 8.8.2. -/
theorem BLS12381G2.lands : ∀ S ∈ [BLS12381G2_XMD_SHA256_SSWU_RO, BLS12381G2_XMD_SHA256_SSWU_NU],
    S.Lands E.OnCurve none BLS12381.r :=
  lands_of Weierstrass.Point.val_add Weierstrass.Point.val_nsmul
    (sswu_AB0_onCurve recommended.criteria (isSqrt_ts_ct _) iso_map_onCurve :) clear

/-- 7, 8.2 to 8.7: on these curves `h_eff` is the cofactor. -/
theorem h_eff_eq :
    (∀ S ∈ [P256_XMD_SHA256_SSWU_RO, P256_XMD_SHA256_SSWU_NU],
      S.E = P256.E ∧ Nat.card P256.E.Point = S.h_eff * Sp800186.P256.n) ∧
    (∀ S ∈ [P384_XMD_SHA384_SSWU_RO, P384_XMD_SHA384_SSWU_NU],
      S.E = P384.E ∧ Nat.card P384.E.Point = S.h_eff * Sp800186.P384.n) ∧
    (∀ S ∈ [P521_XMD_SHA512_SSWU_RO, P521_XMD_SHA512_SSWU_NU],
      S.E = P521.E ∧ Nat.card P521.E.Point = S.h_eff * Sp800186.P521.n) ∧
    (∀ S ∈ [curve25519_XMD_SHA512_ELL2_RO, curve25519_XMD_SHA512_ELL2_NU],
      S.E = curve25519 ∧ Nat.card curve25519.Point = S.h_eff * curve25519.order) ∧
    (∀ S ∈ [edwards25519_XMD_SHA512_ELL2_RO, edwards25519_XMD_SHA512_ELL2_NU],
      S.E = edwards25519.E ∧ Nat.card edwards25519.E.Point = S.h_eff * edwards25519.order) ∧
    (∀ S ∈ [curve448_XOF_SHAKE256_ELL2_RO, curve448_XOF_SHAKE256_ELL2_NU],
      S.E = curve448 ∧ Nat.card curve448.Point = S.h_eff * curve448.order) ∧
    (∀ S ∈ [edwards448_XOF_SHAKE256_ELL2_RO, edwards448_XOF_SHAKE256_ELL2_NU],
      S.E = edwards448 ∧ Nat.card edwards448.Point = S.h_eff * edwards448.order) ∧
    (∀ S ∈ [secp256k1_XMD_SHA256_SSWU_RO, secp256k1_XMD_SHA256_SSWU_NU],
      S.E = secp256k1.E ∧ Nat.card secp256k1.E.Point = S.h_eff * Sp800186.secp256k1.n) := by
  have both {α : Type} {a b : α} {C : α → Prop} (ha : C a) (hb : C b) : ∀ S ∈ [a, b], C S :=
    List.forall_mem_cons.2 ⟨ha, List.forall_mem_singleton.2 hb⟩
  have e : Nat.card edwards25519.E.Point = 8 * edwards25519.order := curves_eq.2.2.2.2.2.1 ▸ order_edwards25519.2
  exact ⟨both ⟨rfl, card curves_eq.1 rfl⟩ ⟨rfl, card curves_eq.1 rfl⟩,
    both ⟨rfl, card curves_eq.2.1 rfl⟩ ⟨rfl, card curves_eq.2.1 rfl⟩,
    both ⟨rfl, card curves_eq.2.2.1 rfl⟩ ⟨rfl, card curves_eq.2.2.1 rfl⟩,
    both ⟨rfl, order_curve25519.2⟩ ⟨rfl, order_curve25519.2⟩, both ⟨rfl, e⟩ ⟨rfl, e⟩,
    both ⟨rfl, order_curve448.2⟩ ⟨rfl, order_curve448.2⟩, both ⟨rfl, order_edwards448.2⟩ ⟨rfl, order_edwards448.2⟩,
    both ⟨rfl, card curves_eq.2.2.2.1 rfl⟩ ⟨rfl, card curves_eq.2.2.2.1 rfl⟩⟩

/-- 8.8: both suites of a group have the curve and the `h_eff` of `Clears`. -/
theorem BLS12381.h_eff_eq :
    (∀ S ∈ [BLS12381G1_XMD_SHA256_SSWU_RO, BLS12381G1_XMD_SHA256_SSWU_NU],
      S.E = BLS12381G1.E ∧ Clears BLS12381G1.E BLS12381G1.h r S.h_eff) ∧
    (∀ S ∈ [BLS12381G2_XMD_SHA256_SSWU_RO, BLS12381G2_XMD_SHA256_SSWU_NU],
      S.E = BLS12381G2.E ∧ Clears BLS12381G2.E BLS12381G2.h r S.h_eff) :=
  have both {F Point : Type} {RO : Suite F Point} {ID : Bytes} (C : PointOperations Point → ℕ → Prop)
      (h : C RO.E RO.h_eff) : ∀ S ∈ [RO, { RO with ID, encoding := .encode_to_curve }], C S.E S.h_eff :=
    List.forall_mem_cons.2 ⟨h, List.forall_mem_singleton.2 h⟩
  ⟨both (fun E h => E = _ ∧ Clears _ _ _ h) ⟨rfl, BLS12381G1.clears⟩,
    both (fun E h => E = _ ∧ Clears _ _ _ h) ⟨rfl, BLS12381G2.clears⟩⟩

/-- B. -/
theorem valid_hash_to_ristretto255 {DST expand_message msg P}
    (e : hash_to_ristretto255 DST expand_message msg = some P) : Rfc9496.Valid edwards25519 P := by
  obtain ⟨b, -, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
  exact Rfc9496.ristretto255.valid_Derive b

/-- C. -/
theorem valid_hash_to_decaf448 {DST expand_message msg P}
    (e : hash_to_decaf448 DST expand_message msg = some P) : Rfc9496.Valid edwards448 P := by
  obtain ⟨b, -, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
  exact Rfc9496.decaf448.valid_Derive b

end Standards.Rfc9380
