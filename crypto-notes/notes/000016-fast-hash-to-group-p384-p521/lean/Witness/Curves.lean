import Proof.Instances

/-! # Small curves whose points the kernel counts -/
namespace HashToGroup.Proof.Witness
open Standards

/-- The curve y^2 = x^3 - 3x + b over the field with p elements. -/
def equation (p b : ℕ) [NeZero p] : Standards.Curve (.prime p) := ⟨-3, .ofNat p b⟩

/-- The conditions on a curve; n is the number of points, by going through all pairs of coordinates. -/
class Counted (p b n : ℕ) [NeZero p] : Prop where
  out : p.Prime ∧ 3 < p ∧ p % 4 = 3 ∧ 4 * (-3) ^ 3 + 27 * GF.ofNat p b ^ 2 ≠ 0 ∧ (equation p b).card = n ∧ n % 2 = 1

variable (p b n : ℕ) [NeZero p] [h : Counted p b n]

include h in
theorem oddPrime : GF.OddPrime p := ⟨h.out.1, by have := h.out.2.1; omega⟩

include h in
theorem smooth : have := oddPrime p b n; (equation p b).weierstrass.Smooth :=
  have := oddPrime p b n; ⟨GF.two_ne_zero', h.out.2.2.2.1⟩

/-- The curve, for the theorems of this note. -/
def small : HashToGroup.Proof.Curve :=
  have := oddPrime p b n; have := smooth p b n
  .ofGF (equation p b).weierstrass rfl h.out.2.2.1 h.out.2.1 n
    ((equation p b).card_eq.trans h.out.2.2.2.2.1) h.out.2.2.2.2.2

/-- If a number e that n does not divide annihilates every point, the group is not cyclic. -/
theorem not_cyclic (e : ℕ) (hn : ¬n ∣ e) (he : ∀ x ∈ GF.elements p, ∀ y ∈ GF.elements p,
    (equation p b).OnCurve (some (x, y)) → (equation p b).weierstrass.mul e (some (x, y)) = none) :
    ¬IsAddCyclic (small p b n).Point := fun c => by
  have := oddPrime p b n; have := smooth p b n
  refine hn ((dvd_of_eq ((small p b n).card_eq.symm.trans c.exponent_eq_card.symm)).trans
    (AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun P => ?_))
  let φ := Curve.equivPt (equation p b).weierstrass rfl
  obtain ⟨Q, rfl⟩ := φ.surjective P
  refine (map_nsmul φ e Q).symm.trans (φ.map_eq_zero_iff.2 ?_)
  rcases Q with ⟨_ | ⟨x, y⟩, hQ⟩
  · exact nsmul_zero e
  · exact Subtype.ext ((Weierstrass.Point.val_nsmul ..).trans (he x (GF.mem_elements x) y (GF.mem_elements y) hQ))

instance : Counted 7 6 11 := ⟨by decide +kernel⟩
instance : Counted 31 24 27 := ⟨by decide +kernel⟩
instance : Counted 67 44 63 := ⟨by decide +kernel⟩
instance : Counted 103 11 111 := ⟨by decide +kernel⟩
instance : Counted 127 13 135 := ⟨by decide +kernel⟩

/-- The smallest field, and 2n > 3p. -/
def E7 : HashToGroup.Proof.Curve := small 7 6 11
/-- p = 15 mod 16, positive trace. -/
def E31 : HashToGroup.Proof.Curve := small 31 24 27
/-- p = 3 mod 8, positive trace, not cyclic. -/
def E67 : HashToGroup.Proof.Curve := small 67 44 63
/-- p = 7 mod 16, negative trace. -/
def E103 : HashToGroup.Proof.Curve := small 103 11 111
/-- p = 15 mod 16, negative trace, not cyclic. -/
def E127 : HashToGroup.Proof.Curve := small 127 13 135

instance : E7.Layout := ⟨1, by decide +kernel⟩
instance : E31.Layout := ⟨1, by decide +kernel⟩
instance : E67.Layout := ⟨1, by decide +kernel⟩
instance : E103.Layout := ⟨1, by decide +kernel⟩
instance : E127.Layout := ⟨1, by decide +kernel⟩

theorem E7_shape : E7.p % 16 = 7 ∧ trace E7 = -3 ∧ 3 * E7.p < 2 * E7.n := by decide +kernel
theorem E31_shape : E31.p % 16 = 15 ∧ trace E31 = 5 ∧ E31.n = 3 ^ 3 := by decide +kernel
theorem E67_shape : E67.p % 8 = 3 ∧ trace E67 = 5 ∧ E67.n = 3 ^ 2 * 7 := by decide +kernel
theorem E103_shape : E103.p % 16 = 7 ∧ trace E103 = -7 ∧ E103.n = 3 * 37 := by decide +kernel
theorem E127_shape : E127.p % 16 = 15 ∧ trace E127 = -7 ∧ E127.n = 3 ^ 3 * 5 := by decide +kernel

theorem E67_not_cyclic : ¬IsAddCyclic E67.Point := not_cyclic 67 44 63 21 (by decide) (by decide +kernel)
theorem E127_not_cyclic : ¬IsAddCyclic E127.Point := not_cyclic 127 13 135 45 (by decide) (by decide +kernel)

/-! ## Constants -/

def k7 : Consts E7 := ⟨1, 6, by decide +kernel, ⟨1, by decide +kernel⟩, by decide +kernel⟩
def k67 : Consts E67 := ⟨19, 46, by decide +kernel, ⟨32, by decide +kernel⟩, by decide +kernel⟩
def k103 : Consts E103 := ⟨8, 53, by decide +kernel, ⟨27, by decide +kernel⟩, by decide +kernel⟩

def n31 : Nums := {eta := 4, x0 := 10, B := 2, Binv := 16, K := 7, sqrt2 := 8}
def n127 : Nums := {eta := 31, x0 := 118, B := 54, Binv := 40, K := 26, sqrt2 := 16}
def k31 : ConstsFourth E31 := n31.toConstsFourth E31 2 (by decide +kernel)
def k127 : ConstsFourth E127 := n127.toConstsFourth E127 44 (by decide +kernel)

end HashToGroup.Proof.Witness
