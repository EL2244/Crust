import Proof.Program.Prims
/-! # curve.h, the powers, and the functions that write results -/
namespace HashToGroup.Program
open Standards HashToGroup
open Rfc8017 (I2OSP)
open Rfc9380 (CMOV)

variable {p : ℕ} [NeZero p] [GF.OddPrime p] {E : Weierstrass (GF p)} {L : ℕ} {w : Which} {S : Sem E L w}

/-- Numerals of `GF p` as Spec writes them are those of the field. -/
theorem numeral (n : ℕ) [n.AtLeastTwo] :
    (no_index (@OfNat.ofNat (GF p) n GF.instOfNat)) = @OfNat.ofNat (GF p) n instOfNatAtLeastTwo := rfl

theorem small (n : ℕ) : GF.ofNat p n = (n : GF p) := rfl

theorem cneg {a c r} (h : S.D .fe_cneg [a, c] [r]) : r.f = CNEG a.f c.m := by
  prog S.common h [S.prims]
  rw [h3, h2, CNEG]

theorem equal {a b r} (h : S.D .fe_equal [a, b] [r]) : r.m = decide (a.f = b.f) := by
  prog S.common h [S.prims]
  simp only [h3, h2, sub_eq_zero]

theorem pow_p1d4 {a r} (h : S.D .pow_p1d4 [a] [r]) : r.f = (SQRT a.f).2 := S.chains.p1d4 h

theorem pow_m3d4 {a r} (h : S.D .pow_m3d4 [a] [r]) : r.f = a.f ^ ((p - 3) / 4) := S.chains.m3d4 h

theorem pow_p1d8 {a r} (h : S.D .pow_p1d8 [a] [r]) : r.f = a.f ^ ((p + 1) / 8) := S.chains.p1d8 h

theorem pow_m7d8 {a r} (h : S.D .pow_m7d8 [a] [r]) : r.f = a.f ^ ((p - 7) / 8) := S.chains.m7d8 h

theorem pow2_p1d4 {a b r s} (h : S.D .pow2_p1d4 [a, b] [r, s]) : r.f = (SQRT a.f).2 ∧ s.f = (SQRT b.f).2 := by
  prog S.common h [S.prims, S.chains]
  simp only [h6, h7, h4, h3, h2, SQRT, and_self]

theorem pow2_m3d4 {a b r s} (h : S.D .pow2_m3d4 [a, b] [r, s]) : r.f = a.f ^ ((p - 3) / 4) ∧ s.f = b.f ^ ((p - 3) / 4) := by
  prog S.common h [S.prims, S.chains]
  simp only [h6, h7, h4, h3, h2, and_self]

theorem pow2_p1d8 {a b r s} (h : S.D .pow2_p1d8 [a, b] [r, s]) : r.f = a.f ^ ((p + 1) / 8) ∧ s.f = b.f ^ ((p + 1) / 8) := by
  prog S.common h [S.prims, S.chains]
  simp only [h6, h7, h4, h3, h2, and_self]

theorem pow2_m7d8 {a b r s} (h : S.D .pow2_m7d8 [a, b] [r, s]) : r.f = a.f ^ ((p - 7) / 8) ∧ s.f = b.f ^ ((p - 7) / 8) := by
  prog S.common h [S.prims, S.chains]
  simp only [h6, h7, h4, h3, h2, and_self]

theorem curve_rhs {x r} (h : S.D .curve_rhs [x] [r]) : r.f = g E x.f := by
  prog S.common h [S.prims]
  simp only [*, S.three, S.b, g]; ring

theorem abscissa {v x y} (h : S.D .abscissa [v] [x, y]) : x.f = X0 E + ETA E * v.f ∧ y.f = g E (X0 E + ETA E * v.f) := by
  prog S.common h [S.prims, curve_rhs]
  simp only [*, S.eta, S.x0, add_comm, and_self]

theorem other_numerator {v n} (h : S.D .other_numerator [v] [n]) : n.f = X1 E * v.f - ETA E := by
  prog S.common h [S.prims]
  simp only [*, S.eta, S.x1]

theorem is_root {y a r} (h : S.D .is_root [y, a] [r]) : r.m = decide (y.f ^ 2 = a.f) := by
  prog S.common h [S.prims, equal]
  simp only [*, eq_comm]

theorem triple {a r} (h : S.D .triple [a] [r]) : r.f = 3 * a.f := by
  prog S.common h [S.prims]
  simp only [*, numeral]; ring

theorem nonzero {a r} (h : S.D .nonzero [a] [r]) : r.f = CMOV a.f 1 (a.f = 0) := by
  prog S.common h [S.prims]
  simp only [*, S.one]

theorem cross {a b c d e f r} (h : S.D .cross [a, b, c, d, e, f] [r]) : r.f = (a.f + b.f) * (c.f + d.f) - e.f - f.f := by
  prog S.common h [S.prims]
  simp only [*]

theorem point_add {a b c d e f x y z} (h : S.D .point_add [a, b, c, d, e, f] [x, y, z]) :
    (x.f, y.f, z.f) = FourthRoot.ADD E (a.f, b.f, c.f) (d.f, e.f, f.f) := by
  prog S.common h [S.prims, cross, triple]
  simp only [*, S.b, FourthRoot.ADD, Prod.mk.injEq, numeral]
  refine ⟨?_, ?_, ?_⟩ <;> first | trivial | ring

theorem cmov_ne (a : GF p) : CMOV a 1 (a = 0) ≠ 0 := by
  by_cases h : a = 0 <;> simp [CMOV, h]

theorem scale {x y z i u v} (h : S.D .scale [x, y, z, i] [u, v]) (hi : z.f ≠ 0 → i.f = z.f⁻¹) :
    (u.f, v.f) = (affine (x.f, y.f, z.f)).getD (0, 0) := by
  prog S.common h [S.prims]
  by_cases e : (ρ 2).f = 0
  · simp [*, S.zero, affine, CMOV]
  · simp [*, hi e, affine, CMOV, div_eq_mul_inv]

theorem point_to_affine {x y z u v} (h : S.D .point_to_affine [x, y, z] [u, v]) :
    (u.f, v.f) = (affine (x.f, y.f, z.f)).getD (0, 0) := by
  prog S.common h [S.prims, nonzero, scale]
  exact h5 fun e => by simp [h4 (h3 ▸ cmov_ne _), h3, CMOV, e]

theorem point_to_affine2 {x y z x' y' z' u v u' v'} (h : S.D .point_to_affine2 [x, y, z, x', y', z'] [u, v, u', v']) :
    (u.f, v.f) = (affine (x.f, y.f, z.f)).getD (0, 0) ∧ (u'.f, v'.f) = (affine (x'.f, y'.f, z'.f)).getD (0, 0) := by
  prog S.common h [S.prims, nonzero, scale]
  have a := h6 ▸ cmov_ne (ρ 2).f
  have b := h7 ▸ cmov_ne (ρ 5).f
  replace h9 := h9 (h8 ▸ mul_ne_zero a b)
  refine ⟨h12 fun e => ?_, h14 fun e => ?_⟩
  · rw [h10, h9, h8, ← show (ρ 6).f = (ρ 2).f by simp [h6, CMOV, e]]; field_simp
  · rw [h11, h9, h8, ← show (ρ 7).f = (ρ 5).f by simp [h7, CMOV, e]]; field_simp

theorem put_point {x y z a b c} (h : S.D .put_point [x, y, z] [a, b, c]) : (a.f, b.f, c.f) = (x.f, y.f, z.f) := by
  prog S.common h [S.prims]
  simp only [*]

/-- The strings are the coordinates. -/
def Writes (L : ℕ) (a b : Val (GF p)) (P : GF p × GF p) : Prop :=
  (I2OSP P.1.val L).map (·.toList) = some a.b ∧ (I2OSP P.2.val L).map (·.toList) = some b.b

theorem put_affine {x y a b} (h : S.D .put_affine [x, y] [a, b]) : Writes L a b (x.f, y.f) := by
  prog S.common h [S.prims]
  exact ⟨h2, h3⟩

end HashToGroup.Program
