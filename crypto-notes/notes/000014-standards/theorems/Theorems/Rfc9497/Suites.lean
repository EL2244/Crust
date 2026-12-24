import Theorems.Rfc9380.Suites
import Theorems.Rfc9497.Protocol
import Theorems.Rfc9591

/-! RFC 9497, section 4: the ciphersuites are as 2.1 asks. -/
set_option exponentiation.threshold 1100

namespace Standards.Rfc9497
open Rfc7748 Rfc9380 Fips180
open Rfc9591 (multiples)

section
open Edwards Rfc9496
variable {p : ℕ} [NeZero p] [GF.OddPrime p] {E : Edwards (GF p)} [E.Complete] {G : Group} [GF.OddPrime G.Order]

/-- A group whose elements are the doubles of points, of which those that `c` takes to the same point are equal. -/
private theorem lawful_of_quotient {c : ℕ} {g : E.Point} (order : addOrderOf (c • g) = G.Order)
    (val : G.Element → Extended (GF p)) (Encode : G.Element → Vector Byte G.Ne) (Decode : Vector Byte G.Ne → Option G.Element)
    (zero : val G.Identity = .ofAffine (0, 1)) (base : Represents (val G.Generator) g)
    (add : ∀ A B, val (A + B) = E.addExtended (val A) (val B)) (neg : ∀ A, val (-A) = (val A).neg)
    (mul : ∀ (k : G.Scalar) A, val (k * A) = E.mulExtended k.val (val A))
    (equal : ∀ {A B P Q}, Represents (val A) P → Represents (val B) (Q : E.Point) → (A == B ↔ c • P = c • Q))
    (valid : Valid E (val G.Generator)) (onto : ∀ {A}, Valid E (val A) → ∃ k, A == G.ScalarMultGen k)
    (hash : ∀ {x DST A}, G.hashToGroup x DST = some A → Valid E (val A))
    (serialize : ∀ A, G.SerializeElement A = some (Encode A))
    (deserialize : ∀ buf, G.DeserializeElement buf =
      (Decode buf).bind fun A => Option.bind (guard ¬A == G.Identity) fun _ => some A)
    (canonical : ∀ {A B}, Valid E (val A) → Valid E (val B) → (Encode A = Encode B ↔ A == B))
    (decode : ∀ {buf A}, Decode buf = some A → Valid E (val A) ∧ Encode A = buf)
    (encode : ∀ {A}, Valid E (val A) → ∃ A', Decode (Encode A) = some A' ∧ A == A')
    (scalar : ∀ {buf s}, G.DeserializeScalar buf = some s ↔ G.SerializeScalar s = buf) :
    G.Lawful fun A k => Valid E (val A) ∧ A == G.ScalarMultGen k := by
  obtain ⟨φ, inj, hφ, one, φmul⟩ := multiples order
  have log {A k} : Valid E (val A) ∧ A == G.ScalarMultGen k ↔ ∃ P, Represents (val A) (2 • P) ∧ c • 2 • P = φ k := by
    have (P : E.Point) (hP : Represents (val A) (2 • P)) : A == G.ScalarMultGen k ↔ c • 2 • P = φ k := by
      rw [hφ, smul_comm k.val]; exact equal hP (mul .. ▸ base.mul k.val)
    exact ⟨fun ⟨⟨P, hP⟩, e⟩ => ⟨P, hP, (this P hP).1 e⟩, fun ⟨P, hP, e⟩ => ⟨⟨P, hP⟩, (this P hP).2 e⟩⟩
  have same {A B a b} (hA : Valid E (val A) ∧ A == G.ScalarMultGen a) (hB : Valid E (val B) ∧ B == G.ScalarMultGen b) :
      A == B ↔ a = b := by
    obtain ⟨P, hP, e⟩ := log.1 hA; obtain ⟨Q, hQ, e'⟩ := log.1 hB
    rw [equal hP hQ, e, e']; exact inj.eq_iff
  have identity : Valid E (val G.Identity) ∧ G.Identity == G.ScalarMultGen 0 :=
    log.2 ⟨0, by rw [smul_zero, zero]; exact .ofAffine 0, by simp⟩
  have read {buf A} : G.DeserializeElement buf = some A ↔ Decode buf = some A ∧ ¬A == G.Identity := by
    simp only [deserialize, Option.bind_eq_some_iff, Option.guard_eq_some', Option.some.injEq, exists_const]
    exact ⟨fun ⟨_, e, n, rfl⟩ => ⟨e, n⟩, fun ⟨e, n⟩ => ⟨_, e, n, rfl⟩⟩
  refine ⟨identity, ⟨valid, (equal base (mul .. ▸ base.mul _)).2 ?_⟩, fun hA hB => ?_, fun hA => ?_, fun k hA => ?_, same,
    fun e => (onto (hash e)).imp fun _ h => ⟨hash e, h⟩, fun _ _ => by simp [serialize],
    fun hA hB => by rw [serialize, serialize, Option.some.injEq, canonical hA.1 hB.1, same hA hB],
    fun e => ?_, fun hA n e => ?_, scalar⟩
  · rw [smul_comm, ← hφ, one]
  · obtain ⟨P, hP, e⟩ := log.1 hA; obtain ⟨Q, hQ, e'⟩ := log.1 hB
    exact log.2 ⟨P + Q, add .. ▸ nsmul_add P Q 2 ▸ hP.add hQ, by rw [nsmul_add, nsmul_add, e, e', map_add]⟩
  · obtain ⟨P, hP, e⟩ := log.1 hA
    exact log.2 ⟨-P, neg .. ▸ neg_nsmul P 2 ▸ hP.neg, by rw [neg_nsmul, neg_nsmul, e, map_neg]⟩
  · obtain ⟨P, hP, e⟩ := log.1 hA
    exact log.2 ⟨k.val • P, mul .. ▸ smul_comm k.val 2 P ▸ hP.mul _, by rw [φmul, ← e, smul_comm 2, smul_comm c]⟩
  · obtain ⟨e, n⟩ := read.1 e
    obtain ⟨k, hk⟩ := onto (decode e).1
    exact ⟨⟨k, mt (same ⟨(decode e).1, hk⟩ identity).2 n, (decode e).1, hk⟩, by rw [serialize, (decode e).2]⟩
  · obtain ⟨A', e', s⟩ := encode hA.1
    obtain ⟨k, hk⟩ := onto (decode e').1
    obtain rfl := (same hA ⟨(decode e').1, hk⟩).1 s
    cases (serialize _).symm.trans e
    exact ⟨A', read.2 ⟨e', mt (same ⟨(decode e').1, hk⟩ identity).1 n⟩, (decode e').1, hk⟩

end

private theorem bind_isSome {α β : Type} {x : Option α} {f : α → β} (h : x.isSome) : (x.bind (some <| f ·)).isSome := by
  cases x <;> simp_all

private theorem xmd {H : Hash} {x DST : Bytes} {n : ℕ} (hx : x.length < 2 ^ 32) (hD : DST.length ≤ 255)
    (h : n ≤ 255 * H.L ∧ n < 2 ^ 16 ∧ H.B + 2 ^ 33 < H.max := by decide) : (expand_message_xmd H x DST n).isSome := by
  rw [xmd_eq ⟨h.1, by omega, hD, by omega⟩]; rfl

private theorem hash {H : Hash} {x : Bytes} (hx : x.length < 2 ^ 32) (h : 2 ^ 32 ≤ H.max := by decide) :
    (Sec1.hash H x).isSome := by simp [Sec1.hash, hx.trans_le h]

namespace ristretto255
open Rfc9496 Rfc9496.ristretto255

theorem Order_eq : Order = l := rfl

instance : GF.OddPrime suite.Order := ⟨primes25519.2.1, by decide +kernel⟩

theorem lawful : suite.Lawful fun A k => Valid edwards25519 A ∧ Equals A (suite.ScalarMultGen k) :=
  lawful_of_quotient (G := suite.toGroup) (E := edwards25519) (c := 4) (g := edwards25519.base) (by
      rw [Nat.Coprime.addOrderOf_nsmul (by rw [order_edwards25519.1]; decide +kernel)]; exact order_edwards25519.1)
    (fun A : Element => A) Encode (Decode ·.toList) rfl (.ofAffine edwards25519.base) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (Equals_iff · ·)
    valid_generator.2 (fun {_ : Element} h => (exists_unique_mul_generator h).2.exists) (valid_hash_to_ristretto255 ·) (fun _ => rfl) (fun _ => rfl)
    (Encode_eq_iff · ·) (fun e => ⟨valid_Decode e, Vector.toList_inj.1 (Encode_Decode e)⟩) (Decode_Encode ·) decodeScalar_eq_some

theorem total : suite.Total := ⟨by decide, fun hx hD =>
  ⟨bind_isSome (xmd hx hD), bind_isSome (xmd hx hD), hash hx⟩⟩

theorem serialize (A) : (suite.SerializeElement A).isSome := rfl

theorem top_bits (s : GF Order) : natOfBytesLE (suite.SerializeScalar s) < 2 ^ (256 - 3) := Rfc9591.Ed25519.top_bits s

end ristretto255

namespace decaf448
open Rfc9496 Rfc9496.decaf448

theorem Order_eq : Order = l := rfl

instance : GF.OddPrime suite.Order := ⟨primes448.2.1, by decide +kernel⟩

theorem lawful : suite.Lawful fun A k => Valid edwards448 A ∧ Equals A (suite.ScalarMultGen k) :=
  lawful_of_quotient (G := suite.toGroup) (E := edwards448) (c := 2) (g := 2 • edwards448.base) (by
      rw [← mul_nsmul, Nat.Coprime.addOrderOf_nsmul (by rw [order_edwards448.1]; decide +kernel)]; exact order_edwards448.1)
    (fun A : Element => A) Encode (Decode ·.toList) rfl ((Edwards.Represents.ofAffine edwards448.base).mul 2) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (Equals_iff · ·)
    valid_generator.2 (fun {_ : Element} h => (exists_unique_mul_generator h).2.exists) (valid_hash_to_decaf448 ·) (fun _ => rfl) (fun _ => rfl)
    (Encode_eq_iff · ·) (fun e => ⟨valid_Decode e, Vector.toList_inj.1 (Encode_Decode e)⟩) (Decode_Encode ·) decodeScalar_eq_some

theorem total : suite.Total := ⟨by decide, fun _ hD =>
  ⟨bind_isSome (by simp [xof_eq, hD]), bind_isSome (by simp [xof_eq, hD]), rfl⟩⟩

theorem serialize (A) : (suite.SerializeElement A).isSome := rfl

end decaf448

section
open Sec1 Curve.Point
variable {p : ℕ} [NeZero p] [GF.OddPrime p] (T : Domain (.prime p)) [v : T.Valid] {identifier encoding L H Ne Ns h}

theorem weierstrassSuite_lawful (one : T.h = 1) (lands : ∀ DST x P, encoding.encode DST x = some P → T.OnCurve P) :
    let G := weierstrassSuite identifier T T.n encoding L H Ne Ns h
    G.Lawful fun A k => A = G.ScalarMultGen k := by
  intro G
  obtain ⟨φ, inj, hφ, φone, φmul⟩ := multiples (p := T.n) T.addOrderOf_base
  have e (k) : G.ScalarMultGen k = (φ k).1 := (val_nsmul k.val T.base).symm.trans (congrArg _ (hφ k).symm)
  have onto {A} (hA : T.OnCurve A) : ∃ k, A = (φ k).1 := by
    obtain ⟨k, lt, e⟩ := T.exists_nsmul_base (one ▸ v.prime.not_dvd_one) (P := ⟨A, hA⟩) <| by
      have := card_nsmul_eq_zero' (x := (⟨A, hA⟩ : T.Point)); rwa [v.card, one, one_mul] at this
    exact ⟨⟨k, lt⟩, congrArg Subtype.val ((hφ ⟨k, lt⟩).trans e).symm⟩
  have zero {k} : (φ k).1 = none ↔ k = 0 := by rw [val_eq_none, ← map_zero φ]; exact inj.eq_iff
  have write {A : Point (.prime p)} {buf : Vector Byte Ne} :
      G.SerializeElement A = some buf ↔ A ≠ none ∧ buf.toList = pointToOctets true A := by
    rcases A with _ | A
    · exact iff_of_false nofun fun e => e.1 rfl
    · have := length_pointToOctets true (some A)
      refine Option.some_inj.trans (Vector.toList_inj.symm.trans ?_)
      simp [List.take_of_length_le, this, h, eq_comm]
  have read {A : Point (.prime p)} {buf : Vector Byte Ne} :
      G.DeserializeElement buf = some A ↔ octetsToPoint T.toCurve buf.toList = some A ∧ A ≠ none := by
    change (octetsToPoint T.toCurve buf.toList).bind (fun A => (Sp80056a.ECC.partialValidation T A.val).bind
      fun A => some (some A)) = some A ↔ _
    rcases e : octetsToPoint T.toCurve buf.toList with _ | _ | B
    · simp
    · simp [Sp80056a.ECC.partialValidation, Point.val, eq_comm]
    · simp +contextual [Sp80056a.ECC.partialValidation, Point.val, Fq.ofNat?_val, octetsToPoint_onCurve _ e, ← eq_comm]
  simp only [e]
  constructor
  · exact (zero.2 rfl).symm
  · exact congrArg Subtype.val φone.symm
  · rintro _ _ x y rfl rfl; exact (val_add ..).symm.trans (congrArg _ (map_add φ x y).symm)
  · rintro _ x rfl; exact (val_neg _).symm.trans (congrArg _ (φ.map_neg x).symm)
  · rintro _ x k rfl; exact (val_nsmul ..).symm.trans (congrArg _ (φmul k x).symm)
  · rintro _ _ x y rfl rfl; exact decide_eq_true_iff.trans (Subtype.val_inj.trans inj.eq_iff)
  · exact fun e => onto (lands _ _ _ e)
  · rintro _ x rfl n
    rcases e : (φ x).1 with _ | _
    exacts [absurd (zero.1 e) n, rfl]
  · rintro _ _ x y rfl rfl
    refine ⟨fun s => inj (Subtype.ext ?_ : φ x = φ y), fun s => by rw [s]⟩
    rcases e : G.SerializeElement (φ y).1 with _ | buf
    · rcases e₁ : (φ x).1 with _ | _ <;> rcases e₂ : (φ y).1 with _ | _ <;> simp_all [G, weierstrassSuite]
    · exact Option.some.inj ((octetsToPoint_pointToOctets _ true (φ x).2).symm.trans (by
        rw [← (write.1 (s.trans e)).2, (write.1 e).2, octetsToPoint_pointToOctets _ true (φ y).2]))
  · intro (buf : Vector Byte Ne) A e
    obtain ⟨e, n⟩ := read.1 e
    obtain ⟨k, rfl⟩ := onto (octetsToPoint_onCurve _ e)
    refine ⟨⟨k, mt zero.2 n, rfl⟩, write.2 ⟨n, ?_⟩⟩
    obtain ⟨-, e | e | ⟨x, y, -, e, -⟩⟩ := (octetsToPoint_eq_some_iff _).1 e
    · exact e
    · have := mlen_pos (K := .prime p); have l := length_pointToOctets false (φ k).1
      rw [← e, if_no n, Vector.length_toList, if_no nofun] at l; omega
    · have : φ (-k) = φ k := by rw [map_neg]; exact Subtype.ext ((val_neg _).trans e)
      exact absurd (zero.2 ((mul_eq_zero.1 (show 2 * k = 0 by linear_combination -inj this)).resolve_left
        GF.two_ne_zero')) n
  · rintro buf _ x rfl n s
    exact ⟨_, read.2 ⟨(write.1 s).2 ▸ octetsToPoint_pointToOctets _ true (φ x).2, mt zero.1 n⟩, rfl⟩
  · intro buf s
    refine (octetsToElement_eq_some_iff (K := .prime T.n)).trans ?_
    exact ⟨fun e => (congrArg (Vector.cast h.2) e).trans rfl, fun e => by subst e; rfl⟩

end

theorem weierstrassSuite_serialize {p} [NeZero p] {identifier T Order} [NeZero Order] {encoding L H Ne Ns h} (A) :
    let G := weierstrassSuite (p := p) identifier T Order encoding L H Ne Ns h
    (G.SerializeElement A).isSome ↔ A ≠ G.Identity := by
  cases A
  exacts [iff_of_false nofun (· rfl), iff_of_true rfl nofun]

namespace P256

theorem parameters : Order = Sp800186.P256.n ∧ suite.Nh = 32 ∧ 48 = Rfc9380.L Order 128 := by decide +kernel

instance : GF.OddPrime suite.Order := inferInstanceAs (GF.OddPrime Sp800186.P256.n)

theorem lawful : suite.Lawful fun A k => A = suite.ScalarMultGen k :=
  weierstrassSuite_lawful Sp800186.P256 rfl fun _ _ P e =>
    (congrArg (Weierstrass.OnCurve · P) curves_eq.1).mp (P256.lands _ List.mem_cons_self _ _ _ e).1

theorem total : suite.Total := ⟨by decide, fun hx hD =>
  ⟨(isSome_encode P256_XMD_SHA256_SSWU_RO ..).trans (xmd (H := SHA256.bytes) (n := 2 * 1 * 48) hx hD),
    Option.isSome_map.trans ((isSome_hash_to_field ..).trans (xmd hx hD)), hash hx⟩⟩

end P256

namespace P384

theorem parameters : Order = Sp800186.P384.n ∧ suite.Nh = 48 ∧ 72 = Rfc9380.L Order 192 := by decide +kernel

instance : GF.OddPrime suite.Order := inferInstanceAs (GF.OddPrime Sp800186.P384.n)

theorem lawful : suite.Lawful fun A k => A = suite.ScalarMultGen k :=
  weierstrassSuite_lawful Sp800186.P384 rfl fun _ _ P e =>
    (congrArg (Weierstrass.OnCurve · P) curves_eq.2.1).mp (P384.lands _ List.mem_cons_self _ _ _ e).1

theorem total : suite.Total := ⟨by decide, fun hx hD =>
  ⟨(isSome_encode P384_XMD_SHA384_SSWU_RO ..).trans (xmd (H := SHA384.bytes) (n := 2 * 1 * 72) hx hD),
    Option.isSome_map.trans ((isSome_hash_to_field ..).trans (xmd hx hD)), hash hx⟩⟩

end P384

namespace P521

theorem parameters : Order = Sp800186.P521.n ∧ suite.Nh = 64 ∧ 98 = Rfc9380.L Order 256 := by decide +kernel

instance : GF.OddPrime suite.Order := inferInstanceAs (GF.OddPrime Sp800186.P521.n)

theorem lawful : suite.Lawful fun A k => A = suite.ScalarMultGen k :=
  weierstrassSuite_lawful Sp800186.P521 rfl fun _ _ P e =>
    (congrArg (Weierstrass.OnCurve · P) curves_eq.2.2.1).mp (P521.lands _ List.mem_cons_self _ _ _ e).1

theorem total : suite.Total := ⟨by decide, fun hx hD =>
  ⟨(isSome_encode P521_XMD_SHA512_SSWU_RO ..).trans (xmd (H := SHA512.bytes) (n := 2 * 1 * 98) hx hD),
    Option.isSome_map.trans ((isSome_hash_to_field ..).trans (xmd hx hD)), hash hx⟩⟩

end P521

def suites : List Ciphersuite := [ristretto255.suite, decaf448.suite, P256.suite, P384.suite, P521.suite]

/-- The identifiers differ, and the context strings are short enough for the tags. -/
theorem identifiers : (suites.map (·.identifier)).Nodup ∧
    ∀ G ∈ suites, ∀ mode, (CreateContextString mode G.identifier).length ≤ 242 := by
  refine ⟨by decide +kernel, fun G h mode => ?_⟩
  have : ∀ G ∈ suites, (CreateContextString 0 G.identifier).length ≤ 242 := by decide +kernel
  simpa [CreateContextString] using this G h

open Rfc8032 (ascii) in
/-- The configurations are permitted, and the tags of `HashToGroup` are as RFC 9380, 3.1, recommends. -/
theorem tags : ∀ G ∈ suites, ∀ mode ∈ [modeOPRF, modeVOPRF, modePOPRF], PermittedConfiguration mode G.identifier ∧
    let DST := ascii "HashToGroup-" ++ CreateContextString mode G.identifier
    RecommendedTagLength DST ∧ RecommendedTagFormat DST ∧
      RecommendedTagParts (ascii "HashToGroup-OPRF") (ascii "V1") G.identifier DST := by
  unfold PermittedConfiguration RecommendedTagLength RecommendedTagFormat RecommendedTagParts
  decide +kernel

/-! ## 4.7 -/

theorem closeToPower_iff (p b : ℕ) : CloseToPower p b ↔ |(p : ℝ) - 2 ^ b| < 2 ^ (b / 2 : ℝ) :=
  Rfc9591.closeToPower_iff p b

/-- The condition holds for three of the orders. In 4.4 and 4.5 an integer of `b` bits can exceed the order. -/
theorem closeToPower_orders : CloseToPower ristretto255.Order 252 ∧ CloseToPower P384.Order 384 ∧
    CloseToPower P521.Order 521 ∧ P384.Order < 2 ^ 384 ∧ P521.Order < 2 ^ 521 ∧
    ∀ b, ¬CloseToPower decaf448.Order b ∧ ¬CloseToPower P256.Order b :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun b =>
    ⟨(Rfc9591.closeToPower_orders b).2.2.2 _ List.mem_cons_self, (Rfc9591.closeToPower_orders b).2.2.2 _ (.tail _ (.head _))⟩⟩

theorem L_eq (G : Ciphersuite) (h : 1 < G.Order) : L G = ⌈(3 * ⌈Real.logb 2 G.Order⌉₊ / 2 / 8 : ℝ)⌉₊ := by
  have : ⌈Real.logb 2 G.Order⌉₊ = ceilLog2 G.Order := by
    rw [ceilLog2_eq h]; exact_mod_cast Real.natCeil_logb_natCast 2 G.Order
  refine eq_of_forall_ge_iff fun c => ?_
  rw [this, Nat.ceil_le, div_div, div_le_iff₀ (by norm_num)]
  norm_cast
  unfold L ceilDiv; omega

/-- The lengths, which are the same if the inner division rounds down. -/
theorem L_suites : suites.map L = [48, 84, 48, 72, 98] ∧
    ∀ G ∈ suites, L G = ceilDiv (3 * ceilLog2 G.Order / 2) 8 := by decide +kernel

theorem extraRandomBits_val (G : Ciphersuite) (h : 1 < G.Order) (x : Vector Byte (L G)) :
    (extraRandomBits G (some x)).map (·.val) = some (natOfBytesBE x % G.Order) ∧
      (extraRandomBitsNonzero G (some x) h).map (·.val.val) = some (natOfBytesBE x % (G.Order - 1) + 1) :=
  ⟨rfl, congrArg (some <| · + 1) (by rw [val_mod, ← Int.natCast_mod]; rfl)⟩

/-! ## 5.1 -/

/-- The types of 1.2 admit one length more. -/
theorem withinLimit_iff (x : PrivateInput) : WithinLimit x ↔ x.val.length ≠ 65535 := by
  have := x.2; unfold WithinLimit; omega

theorem SHA256_limit : SHA256.bytes.max = 2 ^ 61 := rfl

end Standards.Rfc9497
