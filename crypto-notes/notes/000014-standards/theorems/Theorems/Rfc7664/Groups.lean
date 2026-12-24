import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Theorems.Domain
import Theorems.Rfc7664.Notation

/-! RFC 7664, section 2: the two kinds of group. -/
namespace Standards.Rfc7664

/-- The elements are those of a group `Γ` of the prime order `q`, under the map `φ`. -/
structure Group.IsGroup (G : Group) {Γ : Type} [AddCommGroup Γ] (φ : Γ → G.Element) : Prop where
  prime : G.q.Prime
  card : Nat.card Γ = G.q
  injective : (G.numbers ∘ φ).Injective
  scalar_op : ∀ x a, G.scalar_op x (φ a) = φ (x • a)
  element_op : ∀ a b, G.element_op (φ a) (φ b) = φ (a + b)
  inverse : ∀ a, G.inverse (φ a) = φ (-a)
  F : ∀ a ≠ 0, (G.F (φ a)).isSome
  validate : ∀ n X, G.validate n = some X → ∃ a ≠ 0, X = φ a ∧ n = G.numbers X

variable {G : Group} {Γ : Type} [AddCommGroup Γ] {φ : Γ → G.Element}

/-- The inverse operation gives what section 2 asks of it. -/
theorem Group.IsGroup.element_op_inverse (h : G.IsGroup φ) (a : Γ) : G.element_op (φ a) (G.inverse (φ a)) = φ 0 := by
  rw [h.inverse, h.element_op, add_neg_cancel]

theorem Group.IsGroup.iterated (h : G.IsGroup φ) (a : Γ) (x : ℕ) : G.iterated (φ a) x = G.scalar_op (x + 1) (φ a) := by
  induction x with
  | zero => simp [Group.iterated, h.scalar_op]
  | succ x ih => rw [Group.iterated, ih, h.scalar_op, h.scalar_op, h.element_op, succ_nsmul' a (x + 1)]

variable {p : ℕ} [NeZero p] [hp : GF.OddPrime p]

namespace ECC
variable (D : Domain (.prime p)) [hD : D.Valid] (one : D.h = 1)

include one in
/-- No point has `y = 0`, since the order of the curve is odd. -/
theorem y_ne_zero {x y : GF p} (h : D.OnCurve (some (x, y))) : y ≠ 0 := by
  rintro rfl
  have two : 2 • (⟨_, h⟩ : D.Point) = 0 := by
    rw [two_nsmul, add_eq_zero_iff_eq_neg, Subtype.ext_iff, Curve.Point.val_neg]; simp [Curve.neg, Weierstrass.neg]
  have := addOrderOf_eq_prime two fun e => nomatch Curve.Point.val_eq_none.2 e
  have dvd := this ▸ addOrderOf_dvd_natCard (⟨_, h⟩ : D.Point)
  rw [hD.card, one, one_mul, Nat.prime_dvd_prime_iff_eq Nat.prime_two hD.prime] at dvd
  exact hD.two_lt.ne dvd

include one in
/-- The valid elements are the points of the curve with `x ≠ 0`. -/
theorem validate_eq_some {n X} :
    validate D n = some X ↔ ∃ x y, x ≠ 0 ∧ D.OnCurve (some (x, y)) ∧ X = some (x, y) ∧ n = some (x.val, y.val) := by
  have pos (x : GF p) : 0 < x.val ↔ x ≠ 0 := by
    rw [Nat.pos_iff_ne_zero, Ne, Ne, not_iff_not]; exact ⟨fun e => GF.ext e, by rintro rfl; rfl⟩
  have on (x y : GF p) : y ^ 2 - x ^ 3 - D.a * x - D.b = 0 ↔ D.OnCurve (some (x, y)) :=
    ⟨fun e => show y ^ 2 = x ^ 3 + D.a * x + D.b by linear_combination e,
      fun (e : y ^ 2 = x ^ 3 + D.a * x + D.b) => by linear_combination e⟩
  rcases n with _ | ⟨u, v⟩
  · simp [validate]
  simp only [validate, bind, Option.bind_eq_some_iff, guard_eq_some, GF.ofNat?_eq_some, on, pure, Option.some.injEq,
    Prod.mk.injEq, exists_const]
  constructor
  · rintro ⟨⟨h, -⟩, x, rfl, y, rfl, e, rfl⟩; exact ⟨x, y, (pos x).1 h, e, rfl, rfl, rfl⟩
  · rintro ⟨x, y, h, e, rfl, rfl, rfl⟩
    exact ⟨⟨(pos x).2 h, (pos y).2 (y_ne_zero D one e)⟩, x, rfl, y, rfl, e, rfl⟩

theorem isGroup : (ECC D one).IsGroup (Subtype.val : D.Point → _) where
  prime := hD.prime
  card := by rw [hD.card, one, one_mul]; rfl
  injective := Point.val_injective.comp Subtype.val_injective
  scalar_op x a := (Curve.Point.val_nsmul x a).symm
  element_op a b := (Curve.Point.val_add a b).symm
  inverse a := (Curve.Point.val_neg a).symm
  F := by
    rintro ⟨_ | P, h⟩ n
    · exact absurd (Curve.Point.val_eq_none.1 rfl) n
    · rfl
  validate n X e := by
    obtain ⟨x, y, -, h, rfl, rfl⟩ := (validate_eq_some D one).1 e
    exact ⟨⟨_, h⟩, (fun e => nomatch Curve.Point.val_eq_none.2 e), rfl, rfl⟩

end ECC

/-- What 2.2 says of the domain parameters. -/
structure FFCDomain.Valid (D : FFCDomain p) : Prop where
  prime : D.q.Prime
  order : orderOf D.G = D.q
  dvd : D.q ∣ (p - 1) / 2

namespace FFC
variable {D : FFCDomain p}

omit [NeZero p] hp in
private theorem val_one [NeZero p] [hp : GF.OddPrime p] : (1 : GF p).val = 1 := Nat.mod_eq_of_lt hp.prime.one_lt

theorem one_lt_val {x : GF p} : 1 < x.val ↔ x ≠ 0 ∧ x ≠ 1 := by
  have : x = 0 ↔ x.val = 0 := ⟨by rintro rfl; rfl, fun e => GF.ext e⟩
  have : x = 1 ↔ x.val = 1 := ⟨by rintro rfl; exact val_one, fun e => GF.ext (e.trans val_one.symm)⟩
  simp only [Ne, *]; omega

/-- For an odd `q`, the valid elements are those of order `q`. -/
theorem validate_eq_some (hq : D.q.Prime) (odd : D.q ≠ 2) {n X} :
    validate D n = some X ↔ orderOf X = D.q ∧ n = X.val := by
  have := Fact.mk hq; have := hp.two_lt
  have pow (x : GF p) : powMod x.val D.q p = 1 ↔ x ^ D.q = 1 := by
    rw [powMod, GF.ofNat_val]; exact ⟨fun e => GF.ext (e.trans val_one.symm), fun e => e ▸ val_one⟩
  simp only [validate, bind, Option.bind_eq_some_iff, guard_eq_some, pure, Option.some.injEq, exists_const]
  constructor
  · rintro ⟨⟨h1, h2⟩, e, rfl⟩
    have v : (GF.ofNat p n).val = n := Nat.mod_eq_of_lt (by omega)
    rw [← v] at h1 e
    exact ⟨orderOf_eq_prime ((pow _).1 e) (one_lt_val.1 h1).2, v.symm⟩
  · rintro ⟨o, rfl⟩
    refine ⟨⟨one_lt_val.2 ⟨?_, ?_⟩, ?_⟩, (pow X).2 (o ▸ pow_orderOf_eq_one X), GF.ofNat_val X⟩
    · rintro rfl; exact hq.ne_zero (by simpa using o.symm)
    · rintro rfl; exact hq.ne_one (by simpa using o.symm)
    · refine lt_of_le_of_ne X.val_lt fun e => odd ?_
      obtain rfl : X = -1 := GF.ext (by rw [GF.val_neg, val_one, Nat.mod_eq_of_lt] <;> omega)
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (o ▸ orderOf_dvd_of_pow_eq_one neg_one_sq)

theorem isGroup (h : D.Valid) :
    (FFC D).IsGroup fun a : Additive (rootsOfUnity D.q (GF p)) => (a.toMul.val.val : GF p) where
  prime := h.prime
  card := (IsPrimitiveRoot.iff_orderOf.2 h.order).card_rootsOfUnity
  injective a b e := Additive.toMul.injective (Subtype.ext (Units.ext (GF.ext e)))
  scalar_op x a := by simp [FFC]
  element_op a b := rfl
  inverse a := by simp [FFC]
  F _ _ := rfl
  validate (n : ℕ) (X : GF p) (e : validate D n = some X) := by
    simp only [validate, bind, Option.bind_eq_some_iff, guard_eq_some, pure, Option.some.injEq, exists_const] at e
    obtain ⟨⟨h1, h2⟩, e, rfl⟩ := e
    have v : (GF.ofNat p n).val = n := Nat.mod_eq_of_lt (by omega)
    refine ⟨.ofMul (rootsOfUnity.mkOfPowEq (GF.ofNat p n) (GF.ext (e.trans val_one.symm))), fun e => ?_, rfl, v.symm⟩
    exact (one_lt_val.1 (v.symm ▸ h1)).2 (congrArg (·.toMul.val.val) e)

end FFC
end Standards.Rfc7664
