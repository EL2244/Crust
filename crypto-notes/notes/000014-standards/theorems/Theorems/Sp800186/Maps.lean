import Theorems.Curve.IsogenyE448
import Theorems.Curve.Models
import Theorems.Rfc7748.Isogeny
import Standards.Sp800186
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange

/-! Appendix B: the mappings between curve models are isomorphisms of groups. -/
namespace Standards.Sp800186
open Edwards Rfc7748
set_option exponentiation.threshold 448
variable {p : ℕ} [NeZero p] [GF.OddPrime p]

/-- 3.2.2, 3.2.3: the curves are those of RFC 7748. -/
theorem curves_eq_rfc7748 : Curve25519.toMontgomery = curve25519 ∧ Curve448.toMontgomery = curve448 ∧
    Edwards25519.toEdwards = edwards25519 ∧ Edwards448.toEdwards = edwards448 ∧ E448.toEdwards = Rfc7748.E448 :=
  ⟨rfl, rfl, congrArg (Edwards.mk _) (by decide +kernel), rfl, congrArg (Edwards.mk _) (by decide +kernel)⟩

/-- 3.2.2, 3.2.3: so are the base points, but for the sign of `y` on E448, and `α` has the other sign for Curve25519. -/
theorem points_eq_rfc7748 : Curve25519.G = curve25519.P ∧ Curve448.G = curve448.P ∧ Edwards25519.G = edwards25519.P ∧
    Edwards448.G = edwards448.P ∧ E448.G = (E448.P.1, -E448.P.2) ∧
    Curve25519.α = -sqrtMinus486664 ∧ Curve448.α = sqrt156324 := by decide +kernel

instance : Edwards25519.Complete := curves_eq_rfc7748.2.2.1 ▸ inferInstance
instance : Edwards448.Complete := inferInstanceAs edwards448.Complete
instance : E448.Complete := curves_eq_rfc7748.2.2.2.2 ▸ inferInstance
instance : Curve25519.Smooth := inferInstanceAs curve25519.Smooth
instance : Curve448.Smooth := inferInstanceAs curve448.Smooth

private theorem edwardsBy (c : GF p) (P) :
    toEdwardsBy (fun (u, v) => (c * u / v, (u - 1) / (u + 1))) P = ofMontgomery c P := by
  rcases P with _ | ⟨u, v⟩
  · rfl
  · simp only [toEdwardsBy, ofMontgomery]; split_ifs with h
    · cases h; simp
    · rfl

private theorem montgomeryBy {E : Edwards (GF p)} [E.Complete] (c : GF p) {P} (h : E.OnCurve P) :
    toMontgomeryBy (fun (x, y) => ((1 + y) / (1 - y), c * (1 + y) / ((1 - y) * x))) P = toMontgomery c P := by
  obtain ⟨x, y⟩ := P
  have := x_eq_zero h
  have : (-1 : GF p) ≠ 1 := fun e => GF.two_ne_zero' (p := p) (by linear_combination -e)
  simp only [toMontgomeryBy, toMontgomery, Prod.mk.injEq]
  split_ifs with h₁ h₂ h₃ h₄ h₅
  exacts [rfl, absurd h₁.2 h₂, by grind, by simp [h₃.1, h₃.2], by grind, by rw [← mul_div_assoc, div_div]]

/-- B.1: the two formulas for the parameters are inverse to each other. -/
theorem montgomeryOf_edwardsOf (M : Montgomery (GF p)) [h : M.Smooth] : montgomeryOf (edwardsOf M) = M := by
  have := h.B; have := h.two
  have e : (M.A + 2) / M.B - (M.A - 2) / M.B = 2 * 2 / M.B := by ring
  simp only [montgomeryOf, edwardsOf, e]; congr 1 <;> field_simp <;> ring

theorem edwardsOf_montgomeryOf (E : Edwards (GF p)) [h : E.Complete] : edwardsOf (montgomeryOf E) = E := by
  have := a_sub_d_ne (E := E); have := h.two
  simp only [montgomeryOf, edwardsOf, show (4 : GF p) = 2 * 2 by norm_num]; congr 1 <;> field_simp <;> ring

instance (E : Edwards (GF p)) [E.Complete] : (montgomeryOf E).Smooth := (matches_montgomery (E := E)).smooth

/-- B.1: the general mappings. -/
theorem edwards_montgomery (E : Edwards (GF p)) [E.Complete] : ∃ φ : E.Point ≃+ (montgomeryOf E).Point,
    (∀ P, (φ P).1 = edwardsToMontgomery P.1) ∧ ∀ Q, (φ.symm Q).1 = montgomeryToEdwards Q.1 :=
  ⟨matches_montgomery.addEquiv,
   fun P => (montgomeryBy 1 P.2).symm.trans (by simp only [edwardsToMontgomery, one_mul]),
   fun Q => (edwardsBy 1 Q.1).symm.trans (by simp only [montgomeryToEdwards, one_mul])⟩

/-- B.1: they apply to Curve25519. On Curve448, `u + 1` is 0 at a point, whose image is not on the curve. -/
theorem general_mappings : (edwardsOf Curve25519.toMontgomery).Complete ∧ Curve448.OnCurve (some (-1, Curve448.α)) ∧
    ¬(edwardsOf Curve448.toMontgomery).OnCurve (montgomeryToEdwards (some (-1, Curve448.α))) :=
  ⟨⟨GF.two_ne_zero', ⟨Curve25519.α * 2 ^ ((p25519 - 1) / 4), by decide +kernel⟩, by decide +kernel,
    GF.not_isSquare (by decide +kernel)⟩, show _ = _ by decide +kernel, show ¬_ = _ by decide +kernel⟩

theorem edwards25519_curve25519 : ∃ φ : Edwards25519.Point ≃+ Curve25519.Point,
    (∀ P, (φ P).1 = Edwards25519.toCurve25519 P.1) ∧ ∀ Q, (φ.symm Q).1 = Curve25519.toEdwards25519 Q.1 :=
  have m : Edwards25519.Matches Curve25519.toMontgomery Curve25519.α := ⟨by decide +kernel, by decide +kernel⟩
  ⟨m.addEquiv, fun P => (montgomeryBy _ P.2).symm, fun Q => (edwardsBy _ Q.1).symm⟩

theorem e448_curve448 : ∃ φ : E448.Point ≃+ Curve448.Point,
    (∀ P, (φ P).1 = E448.toCurve448 P.1) ∧ ∀ Q, (φ.symm Q).1 = Curve448.toE448 Q.1 := by
  have m : E448.Matches ⟨-Curve448.A, -Curve448.B⟩ (-Curve448.α) := ⟨by decide +kernel, by decide +kernel⟩
  have := m.smooth
  refine ⟨m.addEquiv.trans Curve448.flip, fun P => ?_, fun ⟨Q, _⟩ => ?_⟩
  · change (toMontgomery _ P.1).map _ = _
    rw [← montgomeryBy _ P.2]
    simp only [E448.toCurve448, toMontgomeryBy]
    split_ifs
    exacts [rfl, by simp, by
      simp only [Option.map_some, ← neg_sub 1 P.1.2, div_neg, neg_mul, neg_div, add_comm]]
  · change ofMontgomery _ (Q.map _) = _
    rcases Q with _ | ⟨u, v⟩
    · rfl
    simp only [Curve448.toE448, toEdwardsBy, ofMontgomery, Option.map_some]
    split_ifs with h
    · cases h; simp
    · rw [neg_mul_neg, ← neg_div_neg_eq (u + 1)]; congr 2 <;> ring

/-- B.1: the images of the base points. -/
theorem toEdwards_base : Curve25519.toEdwards25519 (some Curve25519.G) = neg Edwards25519.G ∧
    Curve448.toE448 (some Curve448.G) = E448.G := by decide +kernel

/-- B.2. -/
theorem montgomery_weierstrass (M : Montgomery (GF p)) [M.Smooth] (three : (3 : GF p) ≠ 0) :
    ∃ (_ : (weierstrassOf M).Smooth) (φ : M.Point ≃+ (weierstrassOf M).Point),
      ∀ P, (φ P).1 = montgomeryToWeierstrass M P.1 :=
  ⟨M.smooth_weierstrass three, M.equivWeierstrass three, by rintro ⟨_ | _, _⟩ <;> rfl⟩

theorem weierstrassOf_eq : weierstrassOf Curve25519.toMontgomery = W25519.weierstrass ∧
    weierstrassOf Curve448.toMontgomery = W448.weierstrass :=
  ⟨congrArg₂ Weierstrass.mk (by decide +kernel) (by decide +kernel), congrArg₂ Weierstrass.mk (by decide +kernel) (by decide +kernel)⟩

theorem toWeierstrass_base : montgomeryToWeierstrass Curve25519.toMontgomery (some Curve25519.G) = some W25519.G ∧
    montgomeryToWeierstrass Curve448.toMontgomery (some Curve448.G) = some W448.G := by decide +kernel

theorem montgomeryToWeierstrass_one (A u v : GF p) : montgomeryToWeierstrass ⟨A, 1⟩ (some (u, v)) = some (u + A / 3, v) := by
  simp [montgomeryToWeierstrass]

/-- B.2: a Montgomery curve has a point of order two. -/
theorem even_card_montgomery (M : Montgomery (GF p)) [M.Smooth] : 2 ∣ Nat.card M.Point := by
  let T : M.Point := ⟨some (0, 0), by simp [Montgomery.OnCurve]⟩
  have : addOrderOf T = 2 := addOrderOf_eq_prime
    (by rw [two_nsmul]; exact Subtype.ext (show M.add T.1 T.1 = none by simp [T, Montgomery.add])) fun e => by cases congrArg Subtype.val e
  exact this ▸ addOrderOf_dvd_natCard T

private theorem not_minus_three (W : Weierstrass (GF p)) (three : (3 : GF p) ≠ 0) (h : ¬IsSquare (-3 / W.a))
    (C : WeierstrassCurve.VariableChange (GF p)) (b : GF p) : C • W.toAffine ≠ Weierstrass.toAffine ⟨-3, b⟩ := fun e => by
  have e₁ := congrArg (·.a₁) e; have e₂ := congrArg (·.a₂) e; have e₄ := congrArg (·.a₄) e
  simp [Weierstrass.toAffine, WeierstrassCurve.variableChange_def, GF.two_ne_zero'] at e₁ e₂ e₄
  simp [e₁, three] at e₂
  simp [e₁, e₂] at e₄
  have : W.a ≠ 0 := fun z => three (by rw [z] at e₄; linear_combination e₄)
  exact h ⟨(C.u : GF p)⁻¹ ^ 2, by rw [← e₄]; field_simp⟩

/-- B.2: no change of variables leads to `a = -3`. -/
theorem not_isomorphic_minus_three :
    (∀ (C : WeierstrassCurve.VariableChange F25519) b, C • W25519.weierstrass.toAffine ≠ Weierstrass.toAffine ⟨-3, b⟩) ∧
    (∀ (C : WeierstrassCurve.VariableChange F448) b, C • W448.weierstrass.toAffine ≠ Weierstrass.toAffine ⟨-3, b⟩) :=
  ⟨not_minus_three _ (by decide +kernel) (GF.not_isSquare (by decide +kernel)),
   not_minus_three _ (by decide +kernel) (GF.not_isSquare (by decide +kernel))⟩

/-- B.3. -/
theorem edwards_weierstrass (E : Edwards (GF p)) [E.Complete] (three : (3 : GF p) ≠ 0) :
    ∃ (_ : (weierstrassOf (montgomeryOf E)).Smooth) (φ : E.Point ≃+ (weierstrassOf (montgomeryOf E)).Point),
      ∀ P, (φ P).1 = edwardsToWeierstrass E P.1 := by
  obtain ⟨φ, h, -⟩ := edwards_montgomery E
  obtain ⟨_, ψ, h'⟩ := montgomery_weierstrass (montgomeryOf E) three
  exact ⟨_, φ.trans ψ, fun P => by rw [AddEquiv.trans_apply, h', h]; rfl⟩

private theorem one_sub_d : ¬IsSquare (1 - Edwards448.d) := GF.not_isSquare (by decide +kernel)

/-- B.4: the mapping from Edwards448 to E448 divides by no zero, and is a homomorphism of groups. -/
theorem toE448_den_ne {x y} (h : Edwards448.OnCurve (x, y)) : 1 - Edwards448.d * x ^ 2 * y ^ 2 ≠ 0 ∧ y ^ 2 - x ^ 2 ≠ 0 :=
  isogenyOf_den_ne (h := inferInstanceAs Edwards448.Complete) one_sub_d h

theorem edwards448_e448 : ∃ φ : Edwards448.Point →+ E448.Point, ∀ P, (φ P).1 = Edwards448.toE448 P.1 := by
  have : Complete ⟨1, Edwards448.d⟩ := inferInstanceAs Edwards448.Complete
  have : Complete ⟨1, E448.d⟩ := inferInstanceAs E448.Complete
  refine ⟨isogenyHom (d' := E448.d) (α := Curve448.α) one_sub_d (by decide +kernel) (by decide +kernel), fun ⟨(x, y), _⟩ => ?_⟩
  change isogenyOf _ _ (x, y) = Edwards448.toE448 (x, y)
  rw [Edwards448.toE448]
  split_ifs with h
  · rcases h with h | h <;> cases h <;> simp [isogenyOf]
  · rfl

/-- B.4: followed by the mapping of B.1, it is the mapping from Edwards448 to Curve448 of `isogeny448`. -/
theorem toCurve448_toE448 {x y} (h : Edwards448.OnCurve (x, y)) (hx : x ≠ 0) :
    E448.toCurve448 (Edwards448.toE448 (x, y)) = some (edwards448.toMontgomery (x, y)) := by
  obtain ⟨c, f, -, k⟩ := isogeny_den_ne (E := Edwards448.toEdwards) rfl one_sub_d h
  have two : (2 : F448) ≠ 0 := GF.two_ne_zero'
  have α : Curve448.α ≠ 0 := by decide +kernel
  have e : 1 - Edwards448.d * x ^ 2 * y ^ 2 = 2 - (x ^ 2 + y ^ 2) := by linear_combination c
  simp only [Edwards448.toE448, Prod.mk.injEq, hx, false_and, or_self, ite_false, ← c, e, E448.toCurve448, toMontgomeryBy,
    edwards448.toMontgomery]
  have u : (x ^ 2 + y ^ 2) / (y ^ 2 - x ^ 2) - 1 = 2 * x ^ 2 / (y ^ 2 - x ^ 2) := by field_simp; ring
  have u' : (x ^ 2 + y ^ 2) / (y ^ 2 - x ^ 2) + 1 = 2 * y ^ 2 / (y ^ 2 - x ^ 2) := by field_simp; ring
  rcases eq_or_ne y 0 with rfl | hy
  · have : (-1 : F448) ≠ 1 := by decide +kernel
    simp [hx, this]
  · rw [if_no (by simp [α, hx, hy, f]), if_no (by simp [α, hx, hy, f]), u, u', sub_sub]
    congr 2 <;> field_simp

/-- B.4: the last denominator as printed takes the base point off the curve. -/
theorem printed_denominator : let (u, v) := Curve448.G
    ¬Edwards448.OnCurve ((curve448.toEdwards448 (u, v)).1,
      -(u ^ 5 - 2 * u ^ 3 - 4 * u * v ^ 2 + u) / (u ^ 5 - 2 * u ^ 2 * v ^ 2 - 2 * u ^ 3 * v ^ 2 + u)) :=
  show ¬_ = _ by decide +kernel

/-- B.4: the images of the base points. -/
theorem isogeny_base : Edwards448.toE448 Edwards448.G = E448.G ∧ edwards448.toMontgomery Edwards448.G = Curve448.G ∧
    curve448.toEdwards448 Curve448.G = Edwards448.mul 4 Edwards448.G := by decide +kernel

end Standards.Sp800186
