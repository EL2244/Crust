import Theorems.Rfc8032.Ed25519
import Theorems.Rfc8032.Ed448
import Theorems.Rfc9496.Ristretto255
import Theorems.Rfc9591.Protocol

/-! RFC 9591, 6.1 to 6.3: the groups are as 3.1 asks, and the signatures are those of RFC 8032. -/
set_option exponentiation.threshold 1000

namespace Standards.Rfc9591
open Rfc7748 Edwards

section
variable {A : Type} [AddCommGroup A] {b : A}

/-- The multiples of an element of order `p` are a copy of the integers modulo `p`. -/
theorem multiples {p : ℕ} [NeZero p] [h : GF.OddPrime p] (hb : addOrderOf b = p) :
    ∃ φ : GF p →+ A, φ.toFun.Injective ∧ (∀ k, φ k = k.val • b) ∧ φ 1 = b ∧ ∀ k a, φ (k * a) = k.val • φ a := by
  have red (n : ℕ) : (n % p) • b = n • b := hb ▸ mod_addOrderOf_nsmul b n
  refine ⟨.mk' (·.val • b) fun x y => by rw [GF.val_add, red, add_nsmul], fun x y e => ?_, fun _ => rfl, ?_, fun k a => ?_⟩
  · exact GF.ext (nsmul_injOn_Iio_addOrderOf (hb ▸ x.val_lt) (hb ▸ y.val_lt) e)
  · exact (red 1).trans (one_nsmul b)
  · exact (congrArg (· • b) (GF.val_mul ..)).trans ((red _).trans (mul_nsmul' ..))

/-- A group whose elements are the coordinates of points, in a group of order `c p`. -/
theorem Group.lawful_of_points {G : Group} [GF.OddPrime G.Order] [Finite A] {c : ℕ} (val : A → G.Element)
    (inj : val.Injective) (hb : addOrderOf b = G.Order) (card : Nat.card A = c * G.Order) (hc : ¬G.Order ∣ c)
    (zero : G.Identity = val 0) (base : G.B = val b) (add : ∀ P Q, val P + val Q = val (P + Q))
    (neg : ∀ P, -val P = val (-P)) (mul : ∀ P k, G.ScalarMult (val P) k = val (k.val • P))
    (equal : ∀ X Y : G.Element, X == Y ↔ X = Y)
    (encode : A → Vector Byte G.Ne) (serialize : ∀ P buf, G.SerializeElement (val P) = some buf ↔ P ≠ 0 ∧ encode P = buf)
    (canonical : ∀ P ≠ 0, ∀ Q ≠ 0, encode P = encode Q → P = Q)
    (deserialize : ∀ buf X, G.DeserializeElement buf = some X ↔
      ∃ P, X = val P ∧ G.Order • P = 0 ∧ P ≠ 0 ∧ encode P = buf)
    (scalar : ∀ buf s, G.DeserializeScalar buf = some s ↔ G.SerializeScalar s = buf) :
    G.Lawful fun X k => X = G.ScalarBaseMult k := by
  obtain ⟨φ, φinj, hφ, one, φmul⟩ := multiples hb
  have e (k) : G.ScalarBaseMult k = val (φ k) := by rw [Group.ScalarBaseMult, base, mul, hφ]
  have ext {x y} : val (φ x) = val (φ y) ↔ x = y := (inj.comp φinj).eq_iff
  have onto {P : A} (hP : G.Order • P = 0) : ∃ k, φ k = P := by
    let H := AddSubgroup.zmultiples b
    have mem : P ∈ H := by_contra fun n => hc <| by
      have o : addOrderOf (P : A ⧸ H) = G.Order :=
        addOrderOf_eq_prime (by rw [← QuotientAddGroup.mk_nsmul, hP]; rfl) (mt (QuotientAddGroup.eq_zero_iff _).1 n)
      have c := H.card_eq_card_quotient_mul_card_addSubgroup
      rw [card, Nat.card_zmultiples, hb, Nat.mul_left_inj (NeZero.ne _)] at c
      exact c ▸ o ▸ addOrderOf_dvd_natCard _
    obtain ⟨k, rfl⟩ := mem_multiples_iff_mem_zmultiples.2 mem
    exact ⟨.ofNat _ k, by rw [hφ, GF.val_ofNat]; exact hb ▸ mod_addOrderOf_nsmul b k⟩
  have none (P) : G.SerializeElement (val P) = none ↔ P = 0 := by simp [Option.eq_none_iff_forall_ne_some, serialize]
  simp only [e]
  constructor
  · rw [zero, map_zero]
  · rw [base, one]
  · rintro _ _ x y rfl rfl; rw [add, map_add]
  · rintro _ x rfl; rw [neg, map_neg]
  · rintro _ x k rfl; rw [mul, φmul]
  · rintro _ _ x y rfl rfl; rw [equal, ext]
  · rintro _ x rfl; rw [none, ← map_zero φ]; exact φinj.eq_iff
  · rintro _ _ x y rfl rfl; refine ⟨fun h => φinj (?_ : φ x = φ y), fun h => by rw [h]⟩
    by_cases hx : φ x = 0
    · rw [hx, ← (none _).1 (h ▸ (none _).2 hx)]
    · obtain ⟨hy, e⟩ := (serialize ..).1 (h ▸ (serialize ..).2 ⟨hx, rfl⟩)
      exact canonical _ hx _ hy e.symm
  · intro buf X h
    obtain ⟨P, rfl, hP, s⟩ := (deserialize ..).1 h
    exact ⟨(onto hP).imp fun _ h => by rw [h], (serialize ..).2 s⟩
  · rintro buf _ x rfl s
    exact ⟨_, (deserialize ..).2 ⟨_, rfl, by
      rw [hφ, smul_comm, (congrArg (· • b) hb).symm.trans (addOrderOf_nsmul_eq_zero b), smul_zero], (serialize ..).1 s⟩, rfl⟩
  · exact scalar _ _

/-- The equations of RFC 8032 for multiples of the base point. -/
theorem holds_iff {p c k : ℕ} [NeZero p] [GF.OddPrime p] (hb : addOrderOf b = p) (co : c.Coprime p) (q : Rfc8032.Equation)
    {r sk z : GF p} : q.Holds c b (r.val • b) (sk.val • b) z.val k ↔ z = r + GF.ofNat p k * sk := by
  obtain ⟨φ, inj, hφ, -, φmul⟩ := multiples hb
  have zero : p • b = 0 := hb ▸ addOrderOf_nsmul_eq_zero b
  have kill (n : ℕ) : p • n • b = 0 := by rw [smul_comm, zero, smul_zero]
  refine .trans (b := Rfc8032.Equation.plain.Holds c b (r.val • b) (sk.val • b) z.val k) ?_ ?_
  · cases q
    exacts [Rfc8032.Equation.multiplied_iff_plain co zero (kill _) (kill _), .rfl]
  rw [Rfc8032.Equation.Holds, nsmul_eq_mod_nsmul k (kill _), ← GF.val_ofNat, ← hφ, ← hφ, ← hφ, ← φmul, ← map_add]
  exact inj.eq_iff

end

private theorem scalar_iff {p n : ℕ} {buf : Vector Byte n} {s : GF p} (h := by decide +kernel) :
    GF.ofNat? p (natOfBytesLE buf) = some s ↔ s.bytesLE n h = buf := by
  simp [GF.ofNat?_eq_some, ← Vector.toList_inj, GF.bytesLE_eq_iff]

namespace Ed25519
open Rfc8032 Rfc8032.Ed25519

theorem Order_eq : Order = edwards25519.order := by decide +kernel

instance : GF.OddPrime suite.Order := ⟨primes25519.2.1, by decide +kernel⟩

private theorem serialize (P : edwards25519.Point) (buf : Vector Byte 32) :
    suite.SerializeElement P.1 = some buf ↔ P ≠ 0 ∧ encode P.1 = buf := by
  change (if P.1 = (0 : edwards25519.Point).1 then none else some (encode P.1)) = some buf ↔ _
  simp [Subtype.val_inj]

theorem lawful : suite.Lawful fun A k => A = suite.ScalarBaseMult k := by
  refine Group.lawful_of_points (A := edwards25519.Point) Subtype.val Subtype.val_injective order_edwards25519.1
    order_edwards25519.2 (by decide +kernel) rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun P k => mul_eq k.val P)
    (fun (X Y : F × F) => decide_eq_true_iff (p := X = Y)) (encode ·.1) serialize (fun _ _ _ _ => encode_inj)
    (fun (buf : Vector Byte 32) (X : F × F) => ?_) fun _ _ => scalar_iff (p := Order) (n := 32)
  change ((decode buf).bind fun A => Option.bind (guard (A ≠ (0, 1) ∧ mul Order A = (0, 1))) fun _ => some A) = some X ↔
    ∃ P : edwards25519.Point, X = P.1 ∧ Order • P = 0 ∧ P ≠ 0 ∧ encode P.1 = buf
  simp only [Option.bind_eq_some_iff, decode_eq_some, Option.guard_eq_some', Option.some.injEq, exists_const]
  constructor
  · rintro ⟨_, ⟨on, e⟩, ⟨n, o⟩, rfl⟩
    exact ⟨⟨_, on⟩, rfl, Subtype.ext ((mul_eq _ ⟨_, on⟩).symm.trans o), fun z => n (congrArg Subtype.val z), e⟩
  · rintro ⟨P, rfl, o, n, e⟩
    exact ⟨_, ⟨P.2, e⟩, ⟨fun z => n (Subtype.ext z), (mul_eq _ P).trans (congrArg Subtype.val o)⟩, rfl⟩

theorem top_bits (s : GF Order) : natOfBytesLE (suite.SerializeScalar s) < 2 ^ (256 - 3) :=
  (GF.natOfBytesLE_bytesLE 32 s (by decide +kernel)).trans_lt (s.val_lt.trans (by decide +kernel))

/-- On elements of the group, the verification of RFC 8032 is that of Appendix B, with either equation. -/
theorem rfc8032_eq (q : Equation) {r sk z msg signature buf} (hm : Short msg)
    (e : encodeSignature suite (suite.ScalarBaseMult r, z) = some signature)
    (e' : suite.SerializeElement (suite.ScalarBaseMult sk) = some buf) :
    prime_order_verify suite msg (suite.ScalarBaseMult r, z) (suite.ScalarBaseMult sk) =
      some (Rfc8032.Ed25519.verify q .Ed25519 buf msg signature hm) := by
  have mult (k) : suite.ScalarBaseMult k = (k.val • edwards25519.base).1 := mul_eq k.val edwards25519.base
  simp only [encodeSignature, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨R, hR, rfl⟩ := e
  have hc : compute_challenge suite (suite.ScalarBaseMult r) (suite.ScalarBaseMult sk) msg =
      some (.ofNat _ (challenge .Ed25519 R buf msg hm)) := by
    simp only [compute_challenge, hR, e', Option.bind_eq_bind, Option.bind_some]
    exact congrArg (Option.map reduce) (dif_yes (c := _ < 2 ^ 125) (by simp; change 32 + (32 + _) < _; omega) ..)
  obtain ⟨-, rfl⟩ := (serialize ..).1 (mult r ▸ hR)
  obtain ⟨-, rfl⟩ := (serialize ..).1 (mult sk ▸ e')
  rw [prime_order_verify_eq lawful rfl rfl, hc, Option.map_some, Option.some.injEq, Bool.eq_iff_iff, decide_eq_true_eq,
    ← holds_iff (p := suite.Order) order_edwards25519.1 (c := 8) (by decide +kernel) q]
  refine .trans ?_ (verify_iff (e := q) (v := .Ed25519) (hM := hm)).symm
  refine ⟨fun h => ⟨_, _, z, rfl, rfl, h⟩, fun ⟨A, R, S, eA, eσ, h⟩ => ?_⟩
  obtain ⟨eR, eS⟩ := Vector.append_inj eσ
  obtain rfl : z = S := Option.some.inj ((lawful.scalar.2 rfl).symm.trans (lawful.scalar.2 eS.symm))
  cases encode_inj eA; cases encode_inj eR
  exact h

/-- The aggregate of the outputs of `sign` passes the verification of the ciphersuite. -/
theorem verify_aggregate {MIN MAX NUM} {f : Vector suite.Scalar MIN} {L : CommitmentList suite} {msg}
    {shares : Vector suite.Scalar NUM} {d e : Commitment suite → suite.Scalar} (hm : Short msg) (ht : Threshold suite MIN MAX)
    (hs : Selection MIN L.val.length MAX) (hL : ∀ c ∈ L.val, c.2 = (suite.ScalarBaseMult (d c), suite.ScalarBaseMult (e c))) :
    let PK := suite.ScalarBaseMult (polynomial_evaluate suite 0 f)
    List.Forall₂ (fun c z => sign suite c.1 (polynomial_evaluate suite c.1 f) PK (d c, e c) msg L = some z)
      L.val shares.toList →
    ∃ signature ∈ (aggregate suite L msg PK shares).bind (encodeSignature suite),
      ∃ buf ∈ suite.SerializeElement PK, verify msg signature buf hm := by
  intro PK signed
  obtain ⟨⟨_, z⟩, e, ⟨r, rfl⟩, v⟩ :=
    prime_order_verify_aggregate lawful ht hs rfl (fun c hc => Prod.ext_iff.1 (hL c hc)) signed shares
  obtain ⟨R, hR, v'⟩ := Option.bind_eq_some_iff.1 v
  obtain ⟨buf, hbuf, -⟩ := Option.bind_eq_some_iff.1 v'
  have enc : encodeSignature suite (suite.ScalarBaseMult r, z) = some (R ++ suite.SerializeScalar z) := by
    simp only [encodeSignature, show suite.SerializeElement (suite.ScalarBaseMult r) = some R from hR]; rfl
  exact ⟨_, by rw [Option.mem_def, e, Option.bind_some, enc], buf, hbuf,
    (Option.some.inj ((rfc8032_eq .multiplied hm enc hbuf).symm.trans v)).trans (by simp)⟩

end Ed25519

namespace Ed448
open Rfc8032 Rfc8032.Ed448

theorem Order_eq : Order = edwards448.order := by decide +kernel

instance : GF.OddPrime suite.Order := ⟨primes448.2.1, by decide +kernel⟩

private theorem serialize (P : edwards448.Point) (buf : Vector Byte 57) :
    suite.SerializeElement P.1 = some buf ↔ P ≠ 0 ∧ encode P.1 = buf := by
  change (if P.1 = (0 : edwards448.Point).1 then none else some (encode P.1)) = some buf ↔ _
  simp [Subtype.val_inj]

theorem lawful : suite.Lawful fun A k => A = suite.ScalarBaseMult k := by
  refine Group.lawful_of_points (A := edwards448.Point) Subtype.val Subtype.val_injective order_edwards448.1
    order_edwards448.2 (by decide +kernel) rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun P k => mul_eq k.val P)
    (fun (X Y : F × F) => decide_eq_true_iff (p := X = Y)) (encode ·.1) serialize (fun _ _ _ _ => encode_inj)
    (fun (buf : Vector Byte 57) (X : F × F) => ?_) fun _ _ => scalar_iff (p := Order) (n := 57)
  change ((decode buf).bind fun A => Option.bind (guard (A ≠ (0, 1) ∧ mul Order A = (0, 1))) fun _ => some A) = some X ↔
    ∃ P : edwards448.Point, X = P.1 ∧ Order • P = 0 ∧ P ≠ 0 ∧ encode P.1 = buf
  simp only [Option.bind_eq_some_iff, decode_eq_some, Option.guard_eq_some', Option.some.injEq, exists_const]
  constructor
  · rintro ⟨_, ⟨on, e⟩, ⟨n, o⟩, rfl⟩
    exact ⟨⟨_, on⟩, rfl, Subtype.ext ((mul_eq _ ⟨_, on⟩).symm.trans o), fun z => n (congrArg Subtype.val z), e⟩
  · rintro ⟨P, rfl, o, n, e⟩
    exact ⟨_, ⟨P.2, e⟩, ⟨fun z => n (Subtype.ext z), (mul_eq _ P).trans (congrArg Subtype.val o)⟩, rfl⟩

/-- On elements of the group, the verification of RFC 8032 is that of Appendix B, with either equation. -/
theorem rfc8032_eq (q : Equation) {r sk z msg signature buf}
    (e : encodeSignature suite (suite.ScalarBaseMult r, z) = some signature)
    (e' : suite.SerializeElement (suite.ScalarBaseMult sk) = some buf) :
    prime_order_verify suite msg (suite.ScalarBaseMult r, z) (suite.ScalarBaseMult sk) =
      some (Rfc8032.Ed448.verify q (.Ed448 ⟨[], by decide⟩) buf msg signature) := by
  have mult (k) : suite.ScalarBaseMult k = (k.val • edwards448.base).1 := mul_eq k.val edwards448.base
  simp only [encodeSignature, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨R, hR, rfl⟩ := e
  have hc : compute_challenge suite (suite.ScalarBaseMult r) (suite.ScalarBaseMult sk) msg =
      some (.ofNat _ (challenge (.Ed448 ⟨[], by decide⟩) R buf msg)) := by
    simp only [compute_challenge, hR, e', Option.bind_eq_bind, Option.bind_some]
    simp [suite, H, reduce, challenge, Scheme.H, Scheme.dom4, dom4, OCTET, Scheme.PH, group]
  obtain ⟨-, rfl⟩ := (serialize ..).1 (mult r ▸ hR)
  obtain ⟨-, rfl⟩ := (serialize ..).1 (mult sk ▸ e')
  rw [prime_order_verify_eq lawful rfl rfl, hc, Option.map_some, Option.some.injEq, Bool.eq_iff_iff, decide_eq_true_eq,
    ← holds_iff (p := suite.Order) order_edwards448.1 (c := 4) (by decide +kernel) q]
  refine .trans ?_ (verify_iff (e := q) (v := .Ed448 ⟨[], by decide⟩)).symm
  refine ⟨fun h => ⟨_, _, z, rfl, rfl, h⟩, fun ⟨A, R, S, eA, eσ, h⟩ => ?_⟩
  obtain ⟨eR, eS⟩ := Vector.append_inj eσ
  obtain rfl : z = S := Option.some.inj ((lawful.scalar.2 rfl).symm.trans (lawful.scalar.2 eS.symm))
  cases encode_inj eA; cases encode_inj eR
  exact h

/-- The aggregate of the outputs of `sign` passes the verification of the ciphersuite. -/
theorem verify_aggregate {MIN MAX NUM} {f : Vector suite.Scalar MIN} {L : CommitmentList suite} {msg}
    {shares : Vector suite.Scalar NUM} {d e : Commitment suite → suite.Scalar} (ht : Threshold suite MIN MAX)
    (hs : Selection MIN L.val.length MAX) (hL : ∀ c ∈ L.val, c.2 = (suite.ScalarBaseMult (d c), suite.ScalarBaseMult (e c))) :
    let PK := suite.ScalarBaseMult (polynomial_evaluate suite 0 f)
    List.Forall₂ (fun c z => sign suite c.1 (polynomial_evaluate suite c.1 f) PK (d c, e c) msg L = some z)
      L.val shares.toList →
    ∃ signature ∈ (aggregate suite L msg PK shares).bind (encodeSignature suite),
      ∃ buf ∈ suite.SerializeElement PK, verify msg signature buf := by
  intro PK signed
  obtain ⟨⟨_, z⟩, e, ⟨r, rfl⟩, v⟩ :=
    prime_order_verify_aggregate lawful ht hs rfl (fun c hc => Prod.ext_iff.1 (hL c hc)) signed shares
  obtain ⟨R, hR, v'⟩ := Option.bind_eq_some_iff.1 v
  obtain ⟨buf, hbuf, -⟩ := Option.bind_eq_some_iff.1 v'
  have enc : encodeSignature suite (suite.ScalarBaseMult r, z) = some (R ++ suite.SerializeScalar z) := by
    simp only [encodeSignature, show suite.SerializeElement (suite.ScalarBaseMult r) = some R from hR]; rfl
  exact ⟨_, by rw [Option.mem_def, e, Option.bind_some, enc], buf, hbuf,
    (Option.some.inj ((rfc8032_eq .multiplied enc hbuf).symm.trans v)).trans (by simp)⟩

end Ed448

namespace ristretto255
open Rfc9496 Rfc9496.ristretto255

theorem Order_eq : Order = Rfc9496.ristretto255.l := rfl

instance : GF.OddPrime suite.Order := ⟨primes25519.2.1, by decide +kernel⟩

theorem lawful : suite.Lawful fun A k => Valid edwards25519 A ∧ Equals A (suite.ScalarBaseMult k) := by
  obtain ⟨φ, inj, hφ, one, φmul⟩ := multiples (p := suite.Order) (b := 4 • edwards25519.base) <| by
    rw [Nat.Coprime.addOrderOf_nsmul (by rw [order_edwards25519.1]; decide +kernel)]; exact order_edwards25519.1
  have log {A k} : Valid edwards25519 A ∧ Equals A (suite.ScalarBaseMult k) ↔
      ∃ P : edwards25519.Point, Represents A (2 • P) ∧ 4 • 2 • P = φ k := by
    have (P) (hP : Represents A (2 • P)) : Equals A (suite.ScalarBaseMult k) ↔ 4 • 2 • P = φ k := by
      rw [hφ, smul_comm k.val]; exact Equals_iff hP ((Represents.ofAffine edwards25519.base).mul k.val)
    exact ⟨fun ⟨⟨P, hP⟩, e⟩ => ⟨P, hP, (this P hP).1 e⟩, fun ⟨P, hP, e⟩ => ⟨⟨P, hP⟩, (this P hP).2 e⟩⟩
  have equal {A B : suite.Element} {a b} (hA : Valid edwards25519 A ∧ Equals A (suite.ScalarBaseMult a))
      (hB : Valid edwards25519 B ∧ Equals B (suite.ScalarBaseMult b)) : Equals A B ↔ a = b := by
    obtain ⟨P, hP, e⟩ := log.1 hA; obtain ⟨Q, hQ, e'⟩ := log.1 hB
    rw [Equals_iff hP hQ, e, e']; exact inj.eq_iff
  have zero : Valid edwards25519 identity ∧ Equals identity (suite.ScalarBaseMult 0) :=
    log.2 ⟨0, by rw [smul_zero]; exact .ofAffine 0, by simp⟩
  have serialize (A : Element) (buf : Vector Byte 32) :
      suite.SerializeElement A = some buf ↔ ¬Equals A identity ∧ Encode A = buf := by
    change (if Equals A identity then none else some (Encode A)) = some buf ↔ _
    simp
  have deserialize (A : Element) (buf : Vector Byte 32) :
      suite.DeserializeElement buf = some A ↔ Decode buf.toList = some A ∧ ¬Equals A identity := by
    change ((Decode buf.toList).bind fun A => Option.bind (guard ¬Equals A identity) fun _ => some A) = some A ↔ _
    simp only [Option.bind_eq_some_iff, Option.guard_eq_some', Option.some.injEq, exists_const]
    exact ⟨fun ⟨_, e, n, rfl⟩ => ⟨e, n⟩, fun ⟨e, n⟩ => ⟨_, e, n, rfl⟩⟩
  have none (A : Element) : suite.SerializeElement A = none ↔ Equals A identity := by
    rw [Option.eq_none_iff_forall_ne_some]
    exact ⟨fun h => by_contra fun n => h _ ((serialize ..).2 ⟨n, rfl⟩), fun h _ e => ((serialize ..).1 e).1 h⟩
  refine ⟨zero, ⟨valid_generator.2, by decide +kernel⟩, fun hA hB => ?_, fun hA => ?_, fun k hA => ?_, equal,
    fun hA => (none _).trans (equal hA zero), fun {A B a b} hA hB => ?_, fun {buf A} e => ?_, fun {buf A a} hA e => ?_,
    scalar_iff (p := Order) (n := 32)⟩
  · obtain ⟨P, hP, e⟩ := log.1 hA; obtain ⟨Q, hQ, e'⟩ := log.1 hB
    exact log.2 ⟨P + Q, nsmul_add P Q 2 ▸ hP.add hQ, by rw [nsmul_add, nsmul_add, e, e', map_add]⟩
  · obtain ⟨P, hP, e⟩ := log.1 hA
    exact log.2 ⟨-P, neg_nsmul P 2 ▸ hP.neg, by rw [neg_nsmul, neg_nsmul, e, map_neg]⟩
  · obtain ⟨P, hP, e⟩ := log.1 hA
    exact log.2 ⟨k.val • P, smul_comm k.val 2 P ▸ hP.mul _, by rw [φmul, ← e, smul_comm 2, smul_comm 4]⟩
  · by_cases ha : a = 0
    · rw [(none _).2 ((equal hA zero).2 ha), ha]
      exact eq_comm.trans (((none B).trans (equal hB zero)).trans eq_comm)
    · rw [(serialize ..).2 ⟨mt (equal hA zero).1 ha, rfl⟩]
      refine eq_comm.trans ((serialize B _).trans ?_)
      rw [equal hB zero, Encode_eq_iff hB.1 hA.1, equal hB hA]
      exact ⟨fun h => h.2.symm, fun h => h ▸ ⟨ha, rfl⟩⟩
  · obtain ⟨e, n⟩ := (deserialize ..).1 e
    obtain ⟨k, hk, -⟩ := (exists_unique_mul_generator (valid_Decode e)).2
    exact ⟨⟨k, valid_Decode e, hk⟩, (serialize ..).2 ⟨n, Vector.toList_inj.1 (Encode_Decode e)⟩⟩
  · obtain ⟨n, rfl⟩ := (serialize ..).1 e
    obtain ⟨A', e, same⟩ := Decode_Encode hA.1
    obtain ⟨k, hk, -⟩ := (exists_unique_mul_generator (valid_Decode e)).2
    obtain rfl := (equal hA ⟨valid_Decode e, hk⟩).1 same
    have : ¬Equals A' identity := by rwa [equal ⟨valid_Decode e, hk⟩ zero, ← equal hA zero]
    exact ⟨A', (deserialize ..).2 ⟨e, this⟩, valid_Decode e, hk⟩

theorem top_bits (s : GF Order) : natOfBytesLE (suite.SerializeScalar s) < 2 ^ (256 - 3) := Ed25519.top_bits s

end ristretto255

end Standards.Rfc9591
