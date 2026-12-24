import Theorems.Curve
import Theorems.Rfc7748.Primes
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! Section 4: the curves, their orders and the maps between them. -/
namespace Standards.Rfc7748
open Edwards
set_option exponentiation.threshold 448

theorem mod_four : p25519 % 4 = 1 ∧ p448 % 4 = 3 := by decide +kernel

instance : edwards25519.Complete :=
  ⟨GF.two_ne_zero', ⟨2 ^ ((p25519 - 1) / 4), by decide +kernel⟩, by decide +kernel, GF.not_isSquare (by decide +kernel)⟩
instance : E448.Complete := ⟨GF.two_ne_zero', ⟨1, by decide +kernel⟩, by decide +kernel, GF.not_isSquare (by decide +kernel)⟩
instance : edwards448.Complete :=
  ⟨GF.two_ne_zero', ⟨1, by decide +kernel⟩, by decide +kernel, GF.not_isSquare (by decide +kernel)⟩
instance : curve25519.Smooth := ⟨GF.two_ne_zero', by decide +kernel, by decide +kernel⟩
instance : curve448.Smooth := ⟨GF.two_ne_zero', by decide +kernel, by decide +kernel⟩

/-! The base points are on their curves. -/
def curve25519.base : curve25519.Point := ⟨some curve25519.P, show _ = _ by decide +kernel⟩
def edwards25519.base : edwards25519.Point := ⟨edwards25519.P, show _ = _ by decide +kernel⟩
def curve448.base : curve448.Point := ⟨some curve448.P, show _ = _ by decide +kernel⟩
def E448.base : E448.Point := ⟨E448.P, show _ = _ by decide +kernel⟩
def edwards448.base : edwards448.Point := ⟨edwards448.P, show _ = _ by decide +kernel⟩

theorem sqrt_sq : sqrtMinus486664 ^ 2 = -486664 ∧ sqrt156324 ^ 2 = 156324 := by decide +kernel

/-- The maps of 4.1 are inverse isomorphisms of groups, once the two identities are made to correspond. -/
theorem birational25519 : ∃ φ : edwards25519.Point ≃+ curve25519.Point,
    (∀ P ≠ 0, (φ P).1 = some (edwards25519.toMontgomery P.1)) ∧
    (∀ Q uv, Q.1 = some uv → (φ.symm Q).1 = curve25519.toEdwards uv) ∧
    φ edwards25519.base = curve25519.base := by
  have m : edwards25519.Matches curve25519 sqrtMinus486664 := ⟨by decide +kernel, by decide +kernel⟩
  refine ⟨m.addEquiv, fun ⟨(x, y), h⟩ n => ite_eq_right ?_, ?_,
    Subtype.ext (show toMontgomery sqrtMinus486664 edwards25519.P = some curve25519.P by decide +kernel)⟩
  · rintro rfl; exact n (Subtype.ext (Prod.ext ((x_eq_zero h).2 (.inl rfl)) rfl))
  · rintro ⟨_, _⟩ _ rfl; rfl

/-- The maps of 4.2 are an isomorphism of groups `φ` composed with `(x, y) ↦ (x, -y)`, which is `P ↦ T - P` for
the point `T = (0, -1)` of order two. So they are inverse bijections, and they take the identity to `(0, 0)`. -/
theorem birational448 : ∃ (φ : E448.Point ≃+ curve448.Point) (T : E448.Point), T.1 = (0, -1) ∧
    (∀ P ≠ T, (φ (T - P)).1 = some (E448.toMontgomery P.1)) ∧
    (∀ Q uv, Q.1 = some uv → (T - φ.symm Q).1 = curve448.toE448 uv) ∧
    φ (T - E448.base) = curve448.base := by
  have m : E448.Matches ⟨-curve448.A, -curve448.B⟩ (-sqrt156324) := ⟨by decide +kernel, by decide +kernel⟩
  have := m.smooth
  let T : E448.Point := ⟨(0, -1), by simp [OnCurve]⟩
  have sub (P : E448.Point) : (T - P).1 = (P.1.1, -P.1.2) := by simp [T, Point.val_sub, add, neg]
  have first (P) (n : P ≠ T) : ((m.addEquiv.trans curve448.flip) (T - P)).1 = some (E448.toMontgomery P.1) := by
    change (toMontgomery _ (T - P).1).map _ = _
    obtain ⟨⟨x, y⟩, h⟩ := P
    have : -y ≠ 1 := fun e => by
      obtain rfl : y = -1 := by rw [← e, neg_neg]
      exact n (Subtype.ext (Prod.ext ((x_eq_zero h).2 (.inr rfl)) rfl))
    have e : (1 + -y) / (1 - -y) = -((y - 1) / (y + 1)) := by rw [← neg_div]; congr 1 <;> ring
    simp only [sub, toMontgomery, this, ite_false, e, Option.map_some, E448.toMontgomery, neg_neg, neg_mul_neg]
  refine ⟨_, T, rfl, first, ?_, Subtype.ext ((first _ (by decide +kernel)).trans (by decide +kernel))⟩
  rintro ⟨_, _⟩ ⟨u, v⟩ rfl
  rw [sub]
  change (-sqrt156324 * -u / v, -((-u - 1) / (-u + 1))) = _
  rw [neg_mul_neg, ← neg_div, curve448.toE448]; congr 2 <;> ring

private theorem order_of_prime {F} [Field F] [DecidableEq F] {E : Edwards F} [E.Complete] {l : ℕ} (hl : l.Prime)
    {P : E.Point} (h : (E.mulExtended l (.ofAffine P.1)).toAffine = (0, 1)) (n : P.1 ≠ (0, 1)) : addOrderOf P = l :=
  have := Fact.mk hl
  addOrderOf_eq_prime ((Point.nsmul_eq_iff ..).2 h) fun e => n (congrArg Subtype.val e)

private theorem order_two_pow {F} [Field F] [DecidableEq F] {E : Edwards F} [E.Complete] (k : ℕ) (P : E.Point)
    (h : (E.mulExtended (2 ^ (k + 1)) (.ofAffine P.1)).toAffine = (0, 1))
    (n : (E.mulExtended (2 ^ k) (.ofAffine P.1)).toAffine ≠ (0, 1)) : addOrderOf P = 2 ^ (k + 1) :=
  addOrderOf_eq_prime_pow (mt (Point.nsmul_eq_iff ..).1 n) ((Point.nsmul_eq_iff ..).2 h)

/-- A point of order eight. -/
def edwards25519.eight : edwards25519.Point := 
  ⟨(14399317868200118260347934320527232580618823971194345261214217575416788799818,
    55188659117513257062467267217118295137698188065244968500265048394206261417927),
   show _ = _ by decide +kernel⟩

theorem order_eight : addOrderOf edwards25519.eight = 8 :=
  order_two_pow 2 _ (by decide +kernel) (by decide +kernel)

theorem order_edwards25519 : addOrderOf edwards25519.base = edwards25519.order ∧
    Nat.card edwards25519.Point = edwards25519.cofactor * edwards25519.order := by
  have h := order_of_prime primes25519.2.1 (P := edwards25519.base) (by decide +kernel) (by decide +kernel)
  obtain ⟨m, h0, h2, e⟩ := card_eq (k := 2) order_eight h (by decide +kernel) GF.card (by decide +kernel)
  obtain rfl : m = 1 := by omega
  exact ⟨h, e.trans (one_mul _)⟩

theorem order_curve25519 : addOrderOf curve25519.base = curve25519.order ∧
    Nat.card curve25519.Point = curve25519.cofactor * curve25519.order := by
  obtain ⟨φ, -, -, e⟩ := birational25519
  exact ⟨by rw [← e, φ.addOrderOf_eq]; exact order_edwards25519.1,
    (Nat.card_congr φ.toEquiv).symm.trans order_edwards25519.2⟩

private theorem card_of_order448 {E : Edwards F448} [E.Complete] (ha : E.a * 1 ^ 2 = 1) (hd : ¬IsSquare (E.a - E.d)) {P : E.Point}
    (h : addOrderOf P = curve448.order) : Nat.card E.Point = 4 * curve448.order := by
  obtain ⟨m, h0, h2, e⟩ := card_eq (k := 3) (order_four ha) h (by decide +kernel) GF.card (by decide +kernel)
  obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
  · exact e.trans (one_mul _)
  · exact absurd ⟨curve448.order, by rw [e]; ring⟩ (not_eight_dvd_card hd ha)

theorem order_edwards448 : addOrderOf edwards448.base = edwards448.order ∧
    Nat.card edwards448.Point = edwards448.cofactor * edwards448.order :=
  have h := order_of_prime primes448.2.1 (P := edwards448.base) (by decide +kernel) (by decide +kernel)
  ⟨h, card_of_order448 (by decide +kernel) (GF.not_isSquare (by decide +kernel)) h⟩

/-- The point that the text gives on this curve has twice the order of the subgroup. -/
theorem order_E448 : addOrderOf E448.base = 2 * E448.order ∧ addOrderOf (2 • E448.base) = E448.order ∧
    Nat.card E448.Point = E448.cofactor * E448.order := by
  have hl := primes448.2.1
  have e : E448.order • E448.base = ⟨(0, -1), by simp [OnCurve]⟩ := (Point.nsmul_eq_iff ..).2 (by decide +kernel)
  have h2 : (2 * E448.order) • E448.base = 0 := by rw [mul_nsmul', e, Point.two_nsmul_eq_zero]
  have n : 2 • E448.base ≠ 0 := mt (Point.two_nsmul_eq_zero _).1 (by decide +kernel)
  have := Fact.mk hl
  have h : addOrderOf (2 • E448.base) = curve448.order := addOrderOf_eq_prime (by rwa [← mul_nsmul]) n
  refine ⟨addOrderOf_eq_of_nsmul_and_div_prime_nsmul (by decide +kernel) h2 fun q hq d => ?_, h,
    card_of_order448 (by decide +kernel) (GF.not_isSquare (by decide +kernel)) h⟩
  rcases (hq.dvd_mul).1 d with d | d
  · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 d, Nat.mul_div_cancel_left _ two_pos, e]
    decide +kernel
  · rwa [(Nat.prime_dvd_prime_iff_eq hq hl).1 d, show E448.order = curve448.order from rfl, Nat.mul_div_cancel _ hl.pos]

theorem order_curve448 : addOrderOf curve448.base = curve448.order ∧
    Nat.card curve448.Point = curve448.cofactor * curve448.order := by
  obtain ⟨φ, T, hT, -, -, e⟩ := birational448
  refine ⟨?_, (Nat.card_congr φ.toEquiv).symm.trans order_E448.2.2⟩
  rw [← e, φ.addOrderOf_eq]
  refine order_of_prime primes448.2.1 ?_ ?_ <;> rw [Point.val_sub, hT] <;> decide +kernel

/-! ## The numbers of points of A.1 -/

section
variable {p : ℕ} [NeZero p] [GF.OddPrime p]

private theorem card_eq_sum (M : Montgomery (GF p)) : Nat.card M.Point =
    1 + ∑ u, (Finset.univ.filter fun v => M.B * v ^ 2 = u ^ 3 + M.A * u ^ 2 + u).card := by
  let e : Option ((u : GF p) × {v : GF p // M.B * v ^ 2 = u ^ 3 + M.A * u ^ 2 + u}) ≃ M.Point :=
    { toFun := fun | none => ⟨none, trivial⟩ | some ⟨u, v, h⟩ => ⟨some (u, v), h⟩
      invFun := fun | ⟨none, _⟩ => none | ⟨some (u, v), h⟩ => some ⟨u, v, h⟩
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro ⟨_ | _, _⟩ <;> rfl }
  simp only [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma,
    Fintype.card_subtype, add_comm]

private theorem card_eq_char {A B : GF p} (hB : B ≠ 0) : (Nat.card (Montgomery.mk A B).Point : ℤ) =
    p + 1 + quadraticChar _ B * ∑ u, quadraticChar _ (u ^ 3 + A * u ^ 2 + u) := by
  have hc : ringChar (GF p) ≠ 2 := by rw [ringChar.eq (GF p) p]; exact GF.OddPrime.two_lt.ne'
  have (f : GF p) : ((Finset.univ.filter fun v => B * v ^ 2 = f).card : ℤ) = quadraticChar _ B * quadraticChar _ f + 1 := by
    rw [← map_mul, ← quadraticChar_card_sqrts hc, Set.toFinset_ofPred]
    refine congrArg _ (Finset.card_bij (fun v _ => B * v) (fun v h => ?_) (fun _ _ _ _ => mul_left_cancel₀ hB)
      fun w h => ⟨w / B, ?_, mul_div_cancel₀ w hB⟩) <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    · rw [← h]; ring
    · field_simp; exact h
  rw [card_eq_sum]; push_cast
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, GF.card]; ring

/-- `B v² = u³ + A u² + u` has as many points as the curve if `B` is a square. -/
theorem curveOrder_eq (A : GF p) {B : GF p} (hB : B ≠ 0) (s : IsSquare B) :
    curveOrder A = Nat.card (Montgomery.mk A B).Point := by
  have one : curveOrder A = Nat.card (Montgomery.mk A 1).Point := by
    rw [card_eq_sum, curveOrder]
    congr 1
    refine (Fin.sum_univ_def _).symm.trans (Finset.sum_congr rfl fun u _ => ?_)
    simp only [one_mul, List.countP_eq_length_filter]; rfl
  zify; rw [one, card_eq_char hB, card_eq_char one_ne_zero, (quadraticChar_one_iff_isSquare hB).2 s, map_one]

/-- Otherwise it is the twist, and the two numbers add up to `2 (p + 1)`. -/
theorem twistOrder_eq (A : GF p) {B : GF p} (s : ¬IsSquare B) :
    twistOrder A = Nat.card (Montgomery.mk A B).Point ∧ curveOrder A + twistOrder A = 2 * (p + 1) := by
  have := card_eq_char (A := A) (B := B) (by rintro rfl; simp at s)
  have one := card_eq_char (A := A) one_ne_zero
  rw [quadraticChar_neg_one_iff_not_isSquare.2 s] at this
  rw [← curveOrder_eq A one_ne_zero .one, map_one] at one
  unfold twistOrder; omega

private theorem card_cases {A B : GF p} (hB : B ≠ 0) {n : ℕ} (h : Nat.card (Montgomery.mk A 1).Point = n) :
    Nat.card (Montgomery.mk A B).Point = n ∨ Nat.card (Montgomery.mk A B).Point = 2 * (p + 1) - n := by
  rw [← h, ← curveOrder_eq A one_ne_zero .one]
  exact (em (IsSquare B)).imp (curveOrder_eq A hB · |>.symm) (twistOrder_eq A · |>.1.symm)

end

/-- The numbers of points of the curves and their twists. -/
theorem card25519 {B : F25519} (hB : B ≠ 0) : let n := Nat.card (Montgomery.mk curve25519.A B).Point
    n = 8 * curve25519.order ∨ n = 4 * ((2 * (p25519 + 1) - 8 * curve25519.order) / 4) :=
  (card_cases hB order_curve25519.2).imp_right (·.trans (by decide +kernel))

theorem card448 {B : F448} (hB : B ≠ 0) : let n := Nat.card (Montgomery.mk curve448.A B).Point
    n = 4 * curve448.order ∨ n = 4 * ((2 * (p448 + 1) - 4 * curve448.order) / 4) :=
  (card_cases hB order_curve448.2).imp_right (·.trans (by decide +kernel))

end Standards.Rfc7748
