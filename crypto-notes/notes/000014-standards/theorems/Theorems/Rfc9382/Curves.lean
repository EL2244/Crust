import Theorems.Rfc8032.Ed25519
import Theorems.Rfc8032.Ed448
import Theorems.Rfc9382.Protocol
import Theorems.Sp800186.Curves

/-! RFC 9382, section 6: the curves are groups as section 3.2 asks, and `M` and `N` have the order `p`. -/
namespace Standards.Rfc9382
set_option exponentiation.threshold 521

theorem weierstrass.isGroup {K : Fq} [K.Valid] (D : Domain K) [hD : D.Valid] (compress : Bool) :
    (weierstrass D compress).IsGroup (Subtype.val : D.Point → _) where
  injective := Subtype.val_injective
  zero := Curve.Point.val_zero
  add a b := (Curve.Point.val_add a b).symm
  sub a b := (Curve.Point.val_sub a b).symm
  mul k a := (Curve.Point.val_nsmul k a).symm
  decode s (X : Point K) := by
    simp only [weierstrass, Option.filter_eq_some_iff, decide_eq_true_eq, Subtype.range_coe_subtype]
    exact and_congr_left (by rintro rfl; exact ⟨Sec1.octetsToPoint_onCurve _, Sec1.octetsToPoint_pointToOctets _ _⟩)
  prime := hD.prime
  order := ⟨D.base, rfl, hD.order⟩
  card := hD.card.trans (mul_comm ..)

theorem edwards.isGroup {q b p h : ℕ} [NeZero q] [GF.OddPrime q] [NeZero p] {E : Edwards (GF q)} [E.Complete]
    {P : E.Point} {encode} {decode : Vector Byte b → _} (hp : p.Prime) (o : addOrderOf P = p ∧ Nat.card E.Point = h * p)
    (e : ∀ {s X}, decode s = some X ↔ E.OnCurve X ∧ encode X = s) :
    (edwards E P.1 p h encode decode).IsGroup (Subtype.val : E.Point → _) where
  injective := Subtype.val_injective
  zero := rfl
  add _ _ := rfl
  sub a b := (Edwards.Point.val_sub a b).symm
  mul k a := (Edwards.Point.nsmul_eq_iff k a _).1 rfl
  decode s (X : GF q × GF q) := by
    simp only [edwards, Subtype.range_coe_subtype]
    split
    · subst b; simp [e, ← Vector.toList_inj]; exact fun _ => .rfl
    · exact iff_of_false nofun (by rintro ⟨-, rfl⟩; simp_all)
  prime := hp
  order := ⟨P, rfl, o.1⟩
  card := o.2.trans (mul_comm ..)

theorem edwards25519.isGroup : edwards25519.IsGroup (Subtype.val : Rfc7748.edwards25519.Point → _) :=
  edwards.isGroup Rfc7748.primes25519.2.1 Rfc7748.order_edwards25519 Rfc8032.Ed25519.decode_eq_some

theorem edwards448.isGroup : edwards448.IsGroup (Subtype.val : Rfc7748.edwards448.Point → _) :=
  edwards.isGroup Rfc7748.primes448.2.1 Rfc7748.order_edwards448 Rfc8032.Ed448.decode_eq_some

/-- What 3.2 says of the group, `M` and `N`. -/
def Points.Valid (E : Points) : Prop :=
  ∃ (Γ : Type) (_ : AddCommGroup Γ) (φ : Γ → E.G), E.G.IsGroup φ ∧ E.G.h.Coprime E.G.p ∧
    ∃ M N, φ M = E.M ∧ φ N = E.N ∧ addOrderOf M = E.G.p ∧ addOrderOf N = E.G.p

/-- Without a cofactor, every element but `I` has the order `p`. -/
theorem Group.IsGroup.hasOrderP_of_ne {G : Group} {Γ : Type} [AddCommGroup Γ] {φ : Γ → G} (h : G.IsGroup φ)
    (one : G.h = 1) (a : Γ) : G.hasOrderP (φ a) = (φ a ≠ G.I) := by
  have : G.p • φ a = G.I := by rw [h.mul, h.eq_I, ← mul_one G.p, ← one, ← h.card, card_nsmul_eq_zero']
  simp [Group.hasOrderP, this]

private theorem valid_of {G : Group} {Γ : Type} [AddCommGroup Γ] {φ : Γ → G} (h : G.IsGroup φ) {decode M N c}
    (mem : ∀ s X, decode s = some X → X ∈ Set.range φ) (co : G.h.Coprime G.p)
    (o : ∀ a, φ a = (decode M).get c.1 ∨ φ a = (decode N).get c.2 → G.hasOrderP (φ a)) :
    (Points.ofStrings G decode M N c).Valid := by
  obtain ⟨m, hm⟩ := mem M _ (Option.some_get c.1).symm
  obtain ⟨n, hn⟩ := mem N _ (Option.some_get c.2).symm
  exact ⟨Γ, _, φ, h, co, m, n, hm, hn, (h.hasOrderP_iff _).1 (o _ (.inl hm)), (h.hasOrderP_iff _).1 (o _ (.inr hn))⟩

private theorem valid_nist {K : Fq} [K.Valid] (D : Domain K) [D.Valid] {M N c} (one : D.h = 1)
    (ne : ((weierstrass D true).decode M).get c.1 ≠ (weierstrass D true).I ∧
      ((weierstrass D true).decode N).get c.2 ≠ (weierstrass D true).I) :
    (Points.ofStrings (weierstrass D false) (weierstrass D true).decode M N c).Valid :=
  valid_of (weierstrass.isGroup D false) (fun s X e => (((weierstrass.isGroup D true).decode s X).1 e).1)
    (show D.h.Coprime _ from one ▸ Nat.coprime_one_left _) fun a e => by
      rw [(weierstrass.isGroup D false).hasOrderP_of_ne one]; rcases e with e | e <;> rw [e]; exacts [ne.1, ne.2]

theorem P256.valid : P256.points.Valid := valid_nist _ rfl (by decide +kernel)
theorem P384.valid : P384.points.Valid := valid_nist _ rfl (by decide +kernel)
theorem P521.valid : P521.points.Valid := valid_nist _ rfl (by decide +kernel)

theorem edwards25519.valid : edwards25519.points.Valid :=
  valid_of isGroup (fun s X e => ((isGroup.decode s X).1 e).1) (by decide +kernel) (by
    rintro a (e | e) <;> rw [e] <;> decide +kernel)

theorem edwards448.valid : edwards448.points.Valid :=
  valid_of isGroup (fun s X e => ((isGroup.decode s X).1 e).1) (by decide +kernel) (by
    rintro a (e | e) <;> rw [e] <;> decide +kernel)

/-- With SHA-512, the identities can be as long as `len` allows. -/
theorem short_longest : P256_SHA512_HKDF_HMAC.Short (.replicate (2 ^ 64 - 1) 0) (.replicate (2 ^ 64 - 1) 0) := by
  simp only [Ciphersuite.Short, List.length_replicate]; decide +kernel

theorem perUser_longest : let X : Bytes := .replicate (2 ^ 64 - 1) 0
    (∃ h, (perUserM id Fips180.SHA512.bytes X X h).length = 64) ∧ ∃ h, (perUserN id Fips180.SHA512.bytes X X h).length = 64 :=
  ⟨⟨by simp only [List.length_replicate]; decide +kernel, Vector.length_toList⟩,
    by simp only [List.length_replicate]; decide +kernel, Vector.length_toList⟩

/-- The rows of Table 1. -/
def table1 := [P256_SHA256_HKDF_HMAC, P256_SHA512_HKDF_HMAC, P384_SHA256_HKDF_HMAC, P384_SHA512_HKDF_HMAC,
  P521_SHA512_HKDF_HMAC, edwards25519_SHA256_HKDF_HMAC, edwards448_SHA512_HKDF_HMAC, P256_SHA256_HKDF_CMAC,
  P256_SHA512_HKDF_CMAC]

/-- The lengths of `Ke` and of `KcA`. They differ in the last row only. -/
theorem table1_lengths : table1.map (fun S => (8 * (S.Hash.L / 2), 8 * S.k)) =
    [(128, 128), (256, 256), (128, 128), (256, 256), (256, 256), (128, 128), (256, 256), (128, 128), (256, 128)] := rfl

/-- The bits that the output of MHF has beyond those of `p`. Four rows have the 64 that 3.2 mentions. -/
theorem table1_extra_bits : table1.map (fun S => (8 * S.Hash.L - Sec1.clog2 S.G.p : ℤ)) =
    [0, 256, -128, 128, -9, 3, 66, 0, 256] := by decide +kernel

theorem table1_complete : ∀ S ∈ table1, ∀ A B AAD w x y short, S.Exchange A B AAD w x y short := by
  have one {S : Ciphersuite} : Points.Valid ⟨S.G, S.M, S.N⟩ → ∀ A B AAD w x y short, S.Exchange A B AAD w x y short
    | ⟨_, _, _, h, _, _, _, hM, hN, _⟩ => let ⟨_, hP, _⟩ := h.order; Ciphersuite.complete h hP hM hN
  simp only [table1, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨one P256.valid, one P256.valid, one P384.valid, one P384.valid, one P521.valid, one edwards25519.valid,
    one edwards448.valid, one P256.valid, one P256.valid⟩

end Standards.Rfc9382
