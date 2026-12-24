import Proof.Layout
import Proof.Weil.Basic
import Theorems.Sp800186.Curves

/-! # Curves of the standards: the general passage, P-384 and P-521 -/
namespace HashToGroup.Proof
open NistP
open Standards hiding Pt IsAff coords

namespace Curve
variable {p : ℕ} [NeZero p] [GF.OddPrime p] (E : Weierstrass (GF p)) [E.Smooth] (ha : E.a = -3)

include ha in
private theorem map_a : (GF.equivZMod (p := p) : GF p →+* ZMod p) E.a = -3 := by
  rw [ha, map_neg, map_ofNat]

private theorem map_b : (GF.equivZMod (p := p) : GF p →+* ZMod p) E.b = (E.b.val : ZMod p) := rfl

/-- The points of E, as points over ZMod p. -/
noncomputable def equivPt : E.Point ≃+ Pt (-3 : ZMod p) (E.b.val : ZMod p) :=
  Weierstrass.Point.equivAffine.symm.trans <| .ofBijective
    (AddMonoidHom.mk' (M := Pt E.a E.b) (Weil.mapFun _ (map_a E ha) (map_b E))
      (Weil.mapFun_add _ (map_a E ha) (map_b E)))
    ⟨Weil.mapFun_injective _ (map_a E ha) (map_b E), by
      rintro (_ | ⟨x, y, h⟩)
      · exact ⟨0, rfl⟩
      · obtain ⟨x, rfl⟩ := GF.equivZMod.surjective x
        obtain ⟨y, rfl⟩ := GF.equivZMod.surjective y
        have := Weil.nonsingular_map (GF.equivZMod (p := p).symm : ZMod p →+* GF p) (a' := E.a) (b' := E.b)
          (by rw [ha, map_neg, map_ofNat]) (GF.equivZMod.symm_apply_apply E.b) h
        simp only [RingHom.coe_coe, RingEquiv.symm_apply_apply] at this
        exact ⟨.some x y this, rfl⟩⟩

variable (h4 : p % 4 = 3) (h3 : 3 < p) (n : ℕ) (hn : Nat.card E.Point = n) (odd : n % 2 = 1)

/-- A curve of the standards with a = -3, p = 3 mod 4 and an odd number of points. -/
@[reducible] def ofGF : Curve where
  p := p
  b := E.b.val
  n := n
  p_prime := GF.OddPrime.prime
  three_lt_p := h3
  p_mod_four := h4
  disc_ne := fun e => Weierstrass.Smooth.disc (W := E) (GF.equivZMod.injective (by
    rw [ha]; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, map_zero]; exact e))
  card_eq := (Nat.card_congr (equivPt E ha).toEquiv).symm.trans hn
  n_odd := odd

/-- The two groups of points are the same. -/
noncomputable def pointEquiv : E.Point ≃+ (ofGF E ha h4 h3 n hn odd).Point := equivPt E ha

/-- The coordinates correspond. -/
theorem isAff_pointEquiv {x y : GF p} (h : E.OnCurve (some (x, y))) :
    IsAff (pointEquiv E ha h4 h3 n hn odd ⟨_, h⟩) x.toZMod y.toZMod := by
  obtain ⟨Q, e⟩ := Weierstrass.Point.equivAffine.surjective (⟨_, h⟩ : E.Point)
  rw [← e, pointEquiv, equivPt, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  replace e : Standards.coords 1 Q = some (x, y) := congrArg Subtype.val e
  rcases Q with _ | ⟨x', y', h'⟩
  · cases e
  · simp only [Standards.coords, div_one, one_pow, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨_, rfl⟩

end Curve

instance : Sp800186.P384.weierstrass.Smooth := Standards.Curve.Smooth.weierstrass _
instance : Sp800186.P521.weierstrass.Smooth := Standards.Curve.Smooth.weierstrass _

/-- P-384 of SP 800-186. -/
@[irreducible] def P384 : Curve := .ofGF Sp800186.P384.weierstrass rfl (by decide +kernel) (by decide +kernel)
  Sp800186.P384.n (Sp800186.P384.valid.card.trans (one_mul _)) (by decide +kernel)

/-- P-521 of SP 800-186. -/
@[irreducible] def P521 : Curve := .ofGF Sp800186.P521.weierstrass rfl (by decide +kernel) (by decide +kernel)
  Sp800186.P521.n (Sp800186.P521.valid.card.trans (one_mul _)) (by decide +kernel)

instance : P384.Layout := ⟨48, by decide +kernel⟩
instance : P521.Layout := ⟨66, by decide +kernel⟩

end HashToGroup.Proof
