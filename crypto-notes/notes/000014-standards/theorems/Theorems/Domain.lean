import Theorems.BinaryField
import Theorems.Curve.Binary
import Theorems.Curve.Weierstrass
import Theorems.Field

/-! The points of a smooth curve over either kind of field form the group of Mathlib, under the operations of
`Standards.Domain`. -/
namespace Standards
open WeierstrassCurve

namespace Fq
variable {K : Fq}

/-- The parameters give a field: `p` is an odd prime, or the reduction polynomial is irreducible. -/
class Valid (K : Fq) : Prop where
  out : match K with
    | prime p => GF.OddPrime p
    | binary _ r _ => Irreducible (modulus r)

instance {p} [NeZero p] [h : GF.OddPrime p] : (prime p).Valid := ⟨h⟩
instance {m r odd} [h : Fact (Irreducible (modulus r))] : (binary m r odd).Valid := ⟨h.out⟩
theorem Valid.oddPrime {p} [NeZero p] (h : (prime p).Valid) : GF.OddPrime p := h.out
theorem Valid.irreducible {m r odd} (h : (binary m r odd).Valid) : Fact (Irreducible (modulus r)) := ⟨h.out⟩

noncomputable instance (priority := low) : {K : Fq} → [K.Valid] → Field K
  | prime _, h => have := h.oddPrime; inferInstance
  | binary .., h => have := h.irreducible; inferInstance

instance : Fintype K := match K with | prime _ | binary .. => inferInstance

theorem card : Fintype.card K = K.q := match K with
  | prime _ => GF.card
  | binary .. => GF2.card

theorem val_injective : Function.Injective (val (K := K)) := match K with
  | prime _ => fun _ _ => GF.ext
  | binary .. => GF2.val_injective

theorem ofNat?_eq_some {n : ℕ} {a : K} : K.ofNat? n = some a ↔ n = val a := match K, a with
  | prime _, _ => GF.ofNat?_eq_some
  | binary .., _ => GF2.ofNat?_eq_some

theorem ofNat?_val (a : K) : K.ofNat? (val a) = some a := ofNat?_eq_some.2 rfl

theorem ofNat?_eq_none {n : ℕ} : K.ofNat? n = none ↔ K.q ≤ n := match K with
  | prime _ => by simp [ofNat?, GF.ofNat?, q]
  | binary .. => by simp [ofNat?, GF2.ofNat?, q]

theorem mem_elements (a : K) : a ∈ K.elements := match K, a with
  | prime _, a => GF.mem_elements a
  | binary .., a => GF2.mem_elements a

theorem nodup_elements : K.elements.Nodup := match K with
  | prime p => List.nodup_finRange p
  | binary .. => GF2.nodup_elements

end Fq

theorem Point.val_injective {K : Fq} : Function.Injective (Point.val (K := K)) :=
  Option.map_injective fun _ _ e => Prod.ext (Fq.val_injective (congrArg Prod.fst e)) (Fq.val_injective (congrArg Prod.snd e))

namespace Curve
variable {K : Fq} (E : Curve K)

/-- The condition on the coefficients. -/
class Smooth {K : Fq} (E : Curve K) : Prop where
  out : match K, E with
    | Fq.prime _, E => 4 * E.a ^ 3 + 27 * E.b ^ 2 ≠ 0
    | Fq.binary .., E => E.b ≠ 0

theorem Smooth.weierstrass {p} [NeZero p] [GF.OddPrime p] (E : Curve (.prime p)) [h : E.Smooth] : E.weierstrass.Smooth :=
  ⟨GF.two_ne_zero', h.out⟩
theorem Smooth.binaryWeierstrass {m r odd} [Fact (Irreducible (modulus r))] (E : Curve (.binary m r odd))
    [h : E.Smooth] : E.binaryWeierstrass.Smooth := ⟨h.out⟩

/-- The points of the curve. -/
abbrev Point := {P // E.OnCurve P}

instance : Finite E.Point := inferInstanceAs (Finite {_P // _})

theorem card_eq : Nat.card E.Point = E.card := by
  have none : E.OnCurve none := match K, E with | Fq.prime _, _ | Fq.binary .., _ => trivial
  have e : E.Point ≃ Option (Σ x : K, {y : K // E.OnCurve (some (x, y))}) :=
    ⟨fun | ⟨.none, _⟩ => .none | ⟨some (x, y), h⟩ => some ⟨x, y, h⟩,
     fun | .none => ⟨.none, none⟩ | some ⟨x, y, h⟩ => ⟨some (x, y), h⟩,
     by rintro ⟨_ | _, _⟩ <;> rfl, by rintro (_ | _) <;> rfl⟩
  have univ : K.elements.toFinset = Finset.univ := by ext; simp [Fq.mem_elements]
  rw [Nat.card_congr e, Finite.card_option, Nat.card_sigma, card, add_comm, ← List.sum_toFinset _ Fq.nodup_elements, univ]
  congr 2; funext x
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, List.countP_eq_length_filter, ← univ,
    ← List.toFinset_card_of_nodup (Fq.nodup_elements.filter _), List.toFinset_filter]
  simp

/-- The curve in Mathlib. -/
noncomputable def toAffine : {K : Fq} → [K.Valid] → Curve K → Affine K
  | Fq.prime _, _, E => ⟨0, 0, 0, E.a, E.b⟩
  | Fq.binary .., _, E => ⟨1, E.a, 0, 0, E.b⟩

noncomputable instance group : {K : Fq} → [K.Valid] → (E : Curve K) → [E.Smooth] → AddCommGroup E.Point
  | Fq.prime _, h, E, _ => have := h.oddPrime; have := Smooth.weierstrass E
    inferInstanceAs (AddCommGroup E.weierstrass.Point)
  | Fq.binary .., h, E, _ => have := h.irreducible; have := Smooth.binaryWeierstrass E
    inferInstanceAs (AddCommGroup E.binaryWeierstrass.Point)

/-! For a given kind of field the type of the points is written with `GF` or `GF2`, and the group is looked up so. -/
noncomputable instance {p} [NeZero p] [(Fq.prime p).Valid] (E : Curve (.prime p)) [E.Smooth] : AddCommGroup E.Point := group E
noncomputable instance {m r odd} [(Fq.binary m r odd).Valid] (E : Curve (.binary m r odd)) [E.Smooth] :
    AddCommGroup E.Point := group E

/-- The group of points is Mathlib's. -/
noncomputable def Point.equivAffine : {K : Fq} → [K.Valid] → {E : Curve K} → [E.Smooth] → E.toAffine.Point ≃+ E.Point
  | Fq.prime _, h, E, _ => have := h.oddPrime; have := Smooth.weierstrass E
    Weierstrass.Point.equivAffine (W := E.weierstrass)
  | Fq.binary .., h, E, _ => have := h.irreducible; have := Smooth.binaryWeierstrass E
    BinaryWeierstrass.Point.equivAffine (B := E.binaryWeierstrass)

variable {E} [K.Valid] [E.Smooth]

theorem Point.val_equivAffine (P : E.toAffine.Point) : (equivAffine P).1 = coords 1 P := by cases K <;> rfl

theorem Point.val_zero : (0 : E.Point).1 = none := by cases K <;> rfl
theorem Point.val_add (P Q : E.Point) : (P + Q).1 = E.add P.1 Q.1 := by cases K <;> rfl
theorem Point.val_neg (P : E.Point) : (-P).1 = neg P.1 := by cases K <;> rfl
theorem Point.val_sub (P Q : E.Point) : (P - Q).1 = E.sub P.1 Q.1 := by rw [sub_eq_add_neg, val_add, val_neg, sub]
theorem Point.val_nsmul (k : ℕ) (P : E.Point) : (k • P).1 = E.mul k P.1 :=
  (iterate_nsmul (fun a (P : E.Point) => a = P.1) val_zero.symm rfl (by rintro _ _ P Q rfl rfl; exact (val_add ..).symm) k).symm
theorem Point.val_eq_none {P : E.Point} : P.1 = none ↔ P = 0 := by rw [Subtype.ext_iff, val_zero]

end Curve

namespace Domain
variable {K : Fq} [K.Valid]

/-- What SEC 1, 3.1.1 and 3.1.2, and SP 800-186, 3, say of domain parameters. -/
class Valid (D : Domain K) : Prop where
  [smooth : D.toCurve.Smooth]
  onCurve : D.OnCurve (some D.G)
  prime : D.n.Prime
  two_lt : 2 < D.n
  order : addOrderOf (⟨some D.G, onCurve⟩ : D.Point) = D.n
  card : Nat.card D.Point = D.h * D.n

attribute [instance] Valid.smooth

variable (D : Domain K) [h : D.Valid]

instance : GF.OddPrime D.n := ⟨h.prime, h.two_lt⟩

/-- The base point as an element of the group. -/
def base : D.Point := ⟨some D.G, h.onCurve⟩

theorem addOrderOf_base : addOrderOf D.base = D.n := h.order

theorem nsmul_base_eq_zero_iff (k : ℕ) : k • D.base = 0 ↔ D.n ∣ k := by
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, addOrderOf_base]

/-- If `n` does not divide the cofactor, the points that `n` kills are the multiples of `G`. -/
theorem exists_nsmul_base (hn : ¬D.n ∣ D.h) {P : D.Point} (hP : D.n • P = 0) : ∃ k < D.n, k • D.base = P := by
  let H := AddSubgroup.zmultiples D.base
  have mem : P ∈ H := by_contra fun n => hn <| by
    have := Fact.mk h.prime
    have o : addOrderOf (P : D.Point ⧸ H) = D.n :=
      addOrderOf_eq_prime (by rw [← QuotientAddGroup.mk_nsmul, hP]; rfl) (mt (QuotientAddGroup.eq_zero_iff _).1 n)
    have c := H.card_eq_card_quotient_mul_card_addSubgroup
    rw [h.card, Nat.card_zmultiples, addOrderOf_base, Nat.mul_left_inj h.prime.ne_zero] at c
    exact c ▸ o ▸ addOrderOf_dvd_natCard _
  obtain ⟨k, rfl⟩ := mem_multiples_iff_mem_zmultiples.2 mem
  exact ⟨k % D.n, Nat.mod_lt _ h.prime.pos, D.addOrderOf_base ▸ mod_addOrderOf_nsmul ..⟩

end Domain
end Standards
