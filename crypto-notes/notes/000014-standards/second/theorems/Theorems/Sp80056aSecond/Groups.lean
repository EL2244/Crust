import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Theorems.Domain
import Theorems.Rfc7919Second
import Theorems.Sp80056aSecond.Conversions

/-! # SP 800-56A, second text: keys and primitives in Mathlib's groups -/
namespace Standards.Sp80056aSecond
open Real

/-- A setting computes in the abelian group `A`, with a point `G` of prime order. -/
structure Setting.Model (S : Setting) (A : Type) [AddCommGroup A] where
  φ : A → S.Element
  G : A
  injective : Function.Injective φ
  zero : φ 0 = S.zero
  add : ∀ a b, φ (a + b) = S.add (φ a) (φ b)
  smul : ∀ (k : ℕ) a, φ (k • a) = S.smul k (φ a)
  base : φ G = S.base
  order : addOrderOf G = S.order
  prime : S.order.Prime
  coprime : ¬S.order ∣ S.cofactor
  subgroup : ∀ a, S.order • a = 0 → ∃ k : ℕ, a = k • G
  refused : S.key? S.zero = none
  accepted : ∀ k : ℕ, k • G ≠ 0 → (S.key? (φ (k • G))).isSome
  read : ∀ c Q, S.read c = some Q → ∃ a ≠ 0, φ a = S.element Q

namespace Setting.Model
variable {S : Setting} {A : Type} [AddCommGroup A] (m : S.Model A)
include m

theorem smul_eq_zero {k : ℕ} : k • m.G = 0 ↔ S.order ∣ k := by rw [← m.order, addOrderOf_dvd_iff_nsmul_eq_zero]

theorem element_eq {P : Pair S} (h : P.Consistent) : S.element P.key = m.φ (P.secret • m.G) := by
  rw [m.smul, m.base, h]

/-- A primitive refuses a multiple of `G` only if it is the identity. -/
theorem secret_isOk {k : ℕ} : (S.secret (m.φ (k • m.G))).isOk ↔ ¬S.order ∣ k := by
  rw [← m.smul_eq_zero, secret]
  by_cases h : k • m.G = 0
  · simp [h, m.zero, m.refused, orElse, Except.map, Except.isOk, Except.toBool]
  · obtain ⟨Q, e⟩ := Option.isSome_iff_exists.1 (m.accepted k h)
    simp [h, e, orElse, Except.map, Except.isOk, Except.toBool]

/-- 5.6.2.3: full validation passes the elements of the subgroup other than the identity. -/
theorem validate_full {c Q} : S.validate .full c = .ok Q ↔
    S.read c = some Q ∧ ∃ k, 1 ≤ k ∧ k < S.order ∧ S.element Q = m.φ (k • m.G) := by
  rw [validate]
  cases e : S.read c with
  | none => simp [orElse, bind, Except.bind]
  | some R =>
    obtain ⟨a, ne, ha⟩ := m.read _ _ e
    have : S.smul S.order (S.element R) = S.zero ↔ ∃ k, 1 ≤ k ∧ k < S.order ∧ S.element R = m.φ (k • m.G) := by
      simp only [← ha, ← m.smul, ← m.zero, m.injective.eq_iff]
      refine ⟨fun h => ?_, fun ⟨k, _, _, h⟩ => by rw [h, ← mul_nsmul', m.smul_eq_zero]; simp⟩
      obtain ⟨k, rfl⟩ := m.subgroup a h
      refine ⟨k % S.order, Nat.pos_of_ne_zero fun z => ne ?_, Nat.mod_lt _ m.prime.pos, ?_⟩
      · exact m.smul_eq_zero.2 (Nat.dvd_of_mod_eq_zero z)
      · rw [← m.order, mod_addOrderOf_nsmul]
    simp only [orElse, bind, Except.bind, true_and, ne_eq, this, Option.some.injEq]
    split <;> simp <;> rintro rfl <;> simp_all

/-- 5.7.1: the shared secret comes from `h a b G`. -/
theorem DH_eq (a : ℕ) {B : Pair S} (hB : B.Consistent) :
    S.DH a B.key = S.secret (m.φ ((S.cofactor * (a * B.secret)) • m.G)) := by
  rw [DH, m.element_eq hB, ← m.smul, ← mul_nsmul', mul_assoc]

theorem DH_comm {P Q : Pair S} (hP : P.Consistent) (hQ : Q.Consistent) : S.DH P.secret Q.key = S.DH Q.secret P.key := by
  rw [m.DH_eq _ hP, m.DH_eq _ hQ, mul_comm P.secret]

theorem DH_isOk {N a : ℕ} {B : Pair S} (ha : S.ValidPrivate N a) (hb : S.ValidPrivate N B.secret) (hB : B.Consistent) :
    (S.DH a B.key).isOk := by
  have (x) (h : S.ValidPrivate N x) : ¬S.order ∣ x := Nat.not_dvd_of_pos_of_lt h.1 (h.2.trans_le (min_le_right ..))
  simp [m.DH_eq _ hB, m.secret_isOk, m.prime.dvd_mul, m.coprime, this _ ha, this _ hb]

/-- 5.7.2: each party's implicit secret and implicit key make a key pair. -/
theorem implicitKey_eq {s e : Pair S} (hs : s.Consistent) (he : e.Consistent) :
    S.implicitKey s.key e.key = m.φ ((S.implicitSecret s.secret e).val • m.G) := by
  have : (S.implicitSecret s.secret e).val = (e.secret + S.associate e.key * s.secret) % addOrderOf m.G := by
    rw [implicitSecret, m.order]; exact_mod_cast val_mod ..
  rw [this, mod_addOrderOf_nsmul, implicitKey, m.element_eq hs, m.element_eq he, ← m.smul, ← m.add, ← mul_nsmul', add_nsmul]

theorem MQV_eq (a : ℕ) (e : Pair S) {s' e' : Pair S} (hs : s'.Consistent) (he : e'.Consistent) :
    S.MQV a s'.key e e'.key =
      S.secret (m.φ ((S.cofactor * (S.implicitSecret a e * S.implicitSecret s'.secret e')) • m.G)) := by
  rw [MQV, m.implicitKey_eq hs he, ← m.smul, ← mul_nsmul', mul_assoc]

theorem MQV_comm {s e s' e' : Pair S} (hs : s.Consistent) (he : e.Consistent) (hs' : s'.Consistent) (he' : e'.Consistent) :
    S.MQV s.secret s'.key e e'.key = S.MQV s'.secret s.key e' e.key := by
  rw [m.MQV_eq _ _ hs he, m.MQV_eq _ _ hs' he', mul_comm (S.implicitSecret _ e).val]

/-- With consistent keys, MQV gives an error just when an implicit secret is zero. -/
theorem MQV_isOk (a : ℕ) (e : Pair S) {s' e' : Pair S} (hs : s'.Consistent) (he : e'.Consistent) :
    (S.MQV a s'.key e e'.key).isOk ↔ (S.implicitSecret a e).val ≠ 0 ∧ (S.implicitSecret s'.secret e').val ≠ 0 := by
  have (x : Fin S.order) : S.order ∣ x.val ↔ x.val = 0 := ⟨fun h => Nat.eq_zero_of_dvd_of_lt h x.isLt, fun h => by simp [h]⟩
  simp only [m.MQV_eq _ _ hs he, m.secret_isOk, m.prime.dvd_mul, m.coprime, this, false_or, not_or, ne_eq]

end Setting.Model

/-! ## The two models -/

theorem FFC.proper_eq_some {D : FFC} {y z : GF D.p} : D.proper y = some z ↔ y = z ∧ 2 ≤ z.val ∧ z.val + 2 ≤ D.p := by
  have := y.val_lt
  have (x : GF D.p) : y = x ↔ y.val = x.val := ⟨congrArg _, GF.ext⟩
  have one : (1 : GF D.p).val = 1 % D.p := rfl
  have : y = 0 ∨ y = 1 ∨ y = -1 ↔ ¬(2 ≤ y.val ∧ y.val + 2 ≤ D.p) := by
    simp only [this, GF.val_neg, one, show (0 : GF D.p).val = 0 from Nat.zero_mod _]
    rcases Nat.lt_or_ge 1 D.p with h | h
    · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]; omega
    · omega
  simp only [proper, this, ite_not, Option.ite_none_right_eq_some, Option.some.injEq]
  exact ⟨fun ⟨h, e⟩ => ⟨e, e ▸ h⟩, fun ⟨e, h⟩ => ⟨e ▸ h, e⟩⟩

theorem residue?_eq_some {p : ℕ} [NeZero p] {y : ℤ} {z : GF p} : residue? p y = some z ↔ y = z.val := by
  cases y <;> simp [residue?, GF.ofNat?_eq_some]

theorem FFC.read_eq_some {D : FFC} {y : ℤ} {z : GF D.p} :
    (ffc D).read y = some z ↔ y = z.val ∧ 2 ≤ y ∧ y ≤ D.p - 2 := by
  simp only [bind, Option.bind_eq_some_iff, residue?_eq_some, proper_eq_some]
  exact ⟨fun ⟨_, a, b, c⟩ => by subst b; omega, fun ⟨a, b⟩ => ⟨z, a, rfl, by omega⟩⟩

namespace FFC.Valid
variable {D : FFC} (h : D.Valid)
include h

theorem orderOf_g : orderOf (D.g : ZMod D.p) = D.q := by
  obtain ⟨-, hq, -, h1, hp, e⟩ := h
  have := Fact.mk (isPrime_iff.1 hq)
  refine orderOf_eq_prime (by simpa using congrArg (Nat.cast (R := ZMod D.p)) e) fun z => ?_
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (by omega)] at z
  omega

theorem oddPrime : GF.OddPrime D.p := ⟨isPrime_iff.1 h.1, by have := h.2.2.2; omega⟩

/-- 5.5.1.1: `q` divides `p - 1`. -/
theorem dvd : D.q ∣ D.p - 1 := by
  have := h.oddPrime
  refine h.orderOf_g ▸ ZMod.orderOf_dvd_card_sub_one fun z => ?_
  have := h.2.2.2
  exact absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff ..).1 z)) (by omega)

/-- The group `GF(p)*`. -/
noncomputable def model : (ffc D).Model (Additive (ZMod D.p)ˣ) :=
  have := h.oddPrime
  have hq := isPrime_iff.1 h.2.1
  have ne : (D.g : ZMod D.p) ≠ 0 := fun z => by
    have := h.orderOf_g
    rw [z, orderOf_zero] at this; exact hq.ne_zero this.symm
  have order : orderOf (Units.mk0 _ ne) = D.q := orderOf_units.symm.trans h.orderOf_g
  let e := (GF.equivZMod (p := D.p)).symm
  { φ a := e a.toMul
    G := .ofMul (.mk0 _ ne)
    injective _ _ z := Units.ext (e.injective z)
    zero := map_one e
    add _ _ := map_mul e ..
    smul k a := by simp
    base := map_natCast e _
    order := order
    prime := hq
    coprime := hq.not_dvd_one
    subgroup a ha := by
      obtain ⟨k, -, hk⟩ := (h.orderOf_g ▸ IsPrimitiveRoot.orderOf (D.g : ZMod D.p)).eq_pow_of_pow_eq_one
        (congrArg Units.val ha : (a.toMul : ZMod D.p) ^ D.q = 1)
      exact ⟨k, Units.ext hk.symm⟩
    refused := by simp [proper]
    accepted k hk := by
      have one : (D.g : ZMod D.p) ^ k ≠ 1 := fun z => hk (Units.ext z)
      have neg : (D.g : ZMod D.p) ^ k ≠ -1 := fun z => one <| by
        have : ((D.g : ZMod D.p) ^ k) ^ D.q = 1 := by rw [← pow_mul', pow_mul, ← h.orderOf_g, pow_orderOf_eq_one, one_pow]
        rwa [z, (hq.odd_of_ne_two h.2.2.1).neg_one_pow, ← z] at this
      refine Option.isSome_iff_exists.2 ⟨_, if_no (not_or.2 ⟨(map_ne_zero e).2 (pow_ne_zero k ne), not_or.2 ⟨?_, ?_⟩⟩) ..⟩
      exacts [fun z => one (e.injective (z.trans (map_one e).symm)), fun z => neg (e.injective (z.trans (by simp)))]
    read c Q hQ := by
      have ⟨_, _⟩ := read_eq_some.1 hQ
      have := proper_eq_some.2 ⟨rfl, (by omega : 2 ≤ Q.val ∧ Q.val + 2 ≤ D.p)⟩
      simp only [proper, Option.ite_none_left_eq_some, not_or, and_true] at this
      exact ⟨.ofMul (.mk0 (e.symm Q) (by simp [this.1])), fun z => this.2.1 (by simpa using congrArg (e ·.toMul) z), by simp⟩ }

end FFC.Valid

/-- The group of points, if `n` does not divide the cofactor. -/
noncomputable def ECC.model {K : Fq} [K.Valid] (D : Domain K) [h : D.Valid] (hn : ¬D.n ∣ D.h) : (ecc D).Model D.Point where
  φ P := P.1
  G := D.base
  injective := Subtype.val_injective
  zero := Curve.Point.val_zero
  add := Curve.Point.val_add
  smul := Curve.Point.val_nsmul
  base := rfl
  order := D.addOrderOf_base
  prime := h.prime
  coprime := hn
  subgroup _ ha := (D.exists_nsmul_base hn ha).imp fun _ e => e.2.symm
  refused := rfl
  accepted _ hk := Option.isSome_iff_ne_none.2 (mt Curve.Point.val_eq_none.1 hk)
  read c Q hQ := by
    simp only [bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at hQ
    obtain ⟨_, _, _, _, _, _, on, rfl⟩ := hQ
    exact ⟨⟨_, on⟩, mt Curve.Point.val_eq_none.2 (Option.some_ne_none _), rfl⟩

/-- Appendix D: `(p, (p - 1) / 2, 2)` are valid domain parameters if `q` is prime. -/
theorem FFC.valid_of_listed (D : FFC) (h : (ffc D).Listed) (hq : D.q.Prime) : D.Valid := by
  have shape {p : ℕ} (e : p = 2 * D.q + 1) (a : 2 ^ 64 ∣ p + 1) (b : 2 ^ (p / 2) % p = 1) :
      p.Prime ∧ D.q ≠ 2 ∧ 2 < p ∧ 2 ^ D.q % p = 1 := by
    have q : p / 2 = D.q := by omega
    exact ⟨(Rfc3526Second.prime_of_half (q ▸ hq) a b).1, by omega, by omega, q ▸ b⟩
  obtain ⟨⟨e, g⟩, h⟩ : (D.p = 2 * D.q + 1 ∧ D.g = 2) ∧ (safePrimes.lookup D.p).isSome := by
    simp only [safeStrength] at h
    split at h <;> [exact ⟨‹_›, h⟩; cases h]
  obtain ⟨⟨p, _⟩, mem, eq⟩ := List.lookup_isSome_iff.1 h
  obtain rfl : D.p = p := eq_of_beq eq
  have : 2 ^ 64 ∣ D.p + 1 ∧ 2 ^ (D.p / 2) % D.p = 1 := by
    simp only [safePrimes, List.mem_append, List.mem_map, Prod.mk.injEq] at mem
    rcases mem with ⟨G, hG, e, -⟩ | ⟨G, hG, e, -⟩ <;> rw [← e]
    · have := Rfc3526Second.shape ((by decide : ∀ G ∈ ikeGroups, G.1 ∈ Rfc3526Second.groups) G hG)
      exact ⟨this.1.2.2, this.2⟩
    · have := Rfc7919Second.shape ((by decide : ∀ G ∈ tlsGroups, G.1 ∈ Rfc7919Second.groups) G hG)
      exact ⟨this.1.2.2, this.2⟩
  obtain ⟨a, b, c, d⟩ := shape e this.1 this.2
  exact ⟨isPrime_iff.2 a, isPrime_iff.2 hq, b, by omega, by omega, g ▸ d⟩

end Standards.Sp80056aSecond
