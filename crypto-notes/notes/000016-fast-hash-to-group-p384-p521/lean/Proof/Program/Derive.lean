import Proof.Program.Curve
import Proof.Claims.Derive
/-! # derive.c computes the forms of DERIVE -/
namespace HashToGroup.Program
open Standards HashToGroup
open Rfc9380 (CMOV)

variable {p : ℕ} [NeZero p] [GF.OddPrime p] {E : Weierstrass (GF p)} {L : ℕ} {w : Which} {S : Sem E L w}

theorem mix_ {a b s t} (h : S.D .mix [a, b] [s, t]) : (s.f, t.f) = mix (half a.b, half b.b) := by
  prog S.common h [S.prims]
  simp only [*, mix]

theorem first_try {s v x y} (h : S.D .first_try [s] [v, x, y]) :
    v.f = -s.f ^ 2 ∧ x.f = X0 E + ETA E * -s.f ^ 2 ∧ y.f = g E (X0 E + ETA E * -s.f ^ 2) := by
  prog S.common h [S.prims, abscissa]
  simp only [*, and_self]

theorem choose_element {s t u c r v x y} (h : S.D .choose_element [s, t, u, c] [r, v, x, y]) :
    r.f = CMOV t.f s.f c.m ∧ v.f = CMOV (t.f ^ 2) u.f c.m ∧ x.f = X0 E + ETA E * CMOV (t.f ^ 2) u.f c.m ∧
      y.f = g E (X0 E + ETA E * CMOV (t.f ^ 2) u.f c.m) := by
  prog S.common h [S.prims, abscissa]
  simp only [*, and_self]

theorem signs {y s t a b z o} (h : S.D .signs [y, s, t, a, b] [z, o]) :
    z.f = CNEG y.f (b.m && odd t.f) ∧ o.m = (!b.m || (a.m && odd s.f)) := by
  prog S.common h [S.prims, cneg]
  simp only [*, and_self]

theorem assemble {r v x y o a b c} (h : S.D .assemble [r, v, x, y, o] [a, b, c]) :
    (a.f, b.f, c.f) = (CMOV x.f ((X1 E * v.f - ETA E) * r.f) o.m, y.f, CMOV 1 (v.f * r.f) o.m) := by
  prog S.common h [S.prims, other_numerator]
  simp only [*, S.one]

theorem select_root {s t ws wt xs xt gs gt ys yt a b c} (h : S.D .select_root [s, t, ws, wt, xs, xt, gs, gt, ys, yt] [a, b, c])
    (e : ws.f = -s.f ^ 2 ∧ wt.f = t.f ^ 2 ∧ xs.f = X0 E + ETA E * ws.f ∧ xt.f = X0 E + ETA E * wt.f ∧
      gs.f = g E xs.f ∧ gt.f = g E xt.f ∧ ys.f = (SQRT gs.f).2 ∧ yt.f = (SQRT gt.f).2) :
    (a.f, b.f, c.f) = formA E (s.f, t.f) := by
  prog S.common h [S.prims, is_root, signs, assemble]
  obtain ⟨_, _, _, _, _, _, _, _⟩ := e
  simp only [*, formA, SQRT]

theorem derive_a {a b x y z} (h : S.D .derive_a [a, b] [x, y, z]) : (x.f, y.f, z.f) = formA E (mix (half a.b, half b.b)) := by
  prog S.common h [S.prims, mix_, first_try, abscissa, pow2_p1d4, select_root]
  rw [← h2, h12 (by simp only [*, and_self])]

theorem derive_a_serial {a b x y z} (h : S.D .derive_a_serial [a, b] [x, y, z]) :
    (x.f, y.f, z.f) = formA E (mix (half a.b, half b.b)) := by
  prog S.common h [S.prims, mix_, first_try, abscissa, pow_p1d4, select_root]
  rw [← h2, h12 (by simp only [*, and_self])]

theorem assemble_affine {x y j k o a b} (h : S.D .assemble_affine [x, y, j, k, o] [a, b]) :
    (a.f, b.f) = CMOV (x.f, y.f) (X1 E - ETA E * j.f, y.f * k.f) o.m := by
  prog S.common h [S.prims]
  simp only [*, S.eta, S.x1]
  cases (ρ 4).m <;> rfl

theorem scaled_radicand {d y e a c} (h : S.D .scaled_radicand [d, y] [e, a, c]) :
    e.f = CMOV d.f 1 (d.f = 0) ∧ a.f = y.f * CMOV d.f 1 (d.f = 0) ∧ c.f = y.f * CMOV d.f 1 (d.f = 0) ^ 2 := by
  prog S.common h [S.prims, nonzero]
  simp only [*, true_and]; ring

theorem root_and_inverse {d a e y i s} (h : S.D .root_and_inverse [d, a, e] [y, i, s]) :
    y.f = a.f * e.f ∧ i.f = CNEG (a.f * e.f * e.f) (!s.m) ∧ s.m = decide (a.f * e.f * e.f * d.f = 1) := by
  prog S.common h [S.prims, equal, cneg]
  simp only [*, S.one, and_self]

theorem finish_affine {s t r x y i c d a b z} (h : S.D .finish_affine [s, t, r, x, y, i, c, d] [a, b, z]) :
    (a.f, b.f) = CMOV (x.f, CNEG y.f (d.m && odd t.f))
      (X1 E - ETA E * CNEG i.f c.m, CNEG y.f (d.m && odd t.f) * CNEG i.f c.m * i.f * r.f) (!d.m || (c.m && odd s.f)) := by
  prog S.common h [S.prims, cneg, signs, assemble_affine]
  simp only [*, mul_assoc]

theorem minus (s : GF p) : X0 E + ETA E * -s ^ 2 = X0 E - ETA E * s ^ 2 := by ring

variable [Admissible E]

theorem derive_b {a b x y z} (h : S.D .derive_b [a, b] [x, y, z]) : (x.f, y.f, z.f) = formB E (mix (half a.b, half b.b)) := by
  prog S.common h [S.prims, mix_, first_try, choose_element, pow_p1d4, is_root, signs, assemble]
  replace h7 := h7 (h4.2.2 ▸ Claim.no_root E _)
  simp only [← h2, formB, lines, SQRT, ← minus]
  simp only [*, SQRT]

theorem derive_b_x2 {a b c d x y z u v t} (h : S.D .derive_b_x2 [a, b, c, d] [x, y, z, u, v, t]) :
    (x.f, y.f, z.f) = formB E (mix (half a.b, half b.b)) ∧ (u.f, v.f, t.f) = formB E (mix (half c.b, half d.b)) := by
  prog S.common h [S.prims, mix_, first_try, choose_element, pow2_p1d4, is_root, signs, assemble]
  replace h14 := And.intro (h14.1 (h8.2.2 ▸ Claim.no_root E _)) (h14.2 (h11.2.2 ▸ Claim.no_root E _))
  simp only [← h4, ← h6, formB, lines, SQRT, ← minus]
  simp only [*, SQRT, and_self]

theorem scale_eq (s t : GF p) (c : Bool) : CMOV (CNEG (CMOV (t ^ 2) (-s ^ 2) c) c) 1 (CNEG (CMOV (t ^ 2) (-s ^ 2) c) c = 0) =
    CMOV (CMOV t s c ^ 2) 1 (CMOV t s c = 0) := by
  cases c <;> simp [CMOV, CNEG]

theorem derive_c {a b x y} (h : S.D .derive_c [a, b] [x, y]) : (x.f, y.f) = formC E (mix (half a.b, half b.b)) := by
  prog S.common h [S.prims, mix_, first_try, choose_element, cneg, scaled_radicand, pow_m3d4, root_and_inverse, finish_affine]
  replace h7 := h7 (h4.2.2 ▸ Claim.no_root E _)
  simp only [← h2, formC, ← minus]
  simp only [*, scale_eq]

/-- The flag of form C is the symbol. -/
theorem flag_eq (hp : p % 8 = 7) {A D : GF p} (hA : A ≠ 0) (hD : D ≠ 0) :
    decide (A * D * (A * D ^ 2) ^ ((p - 3) / 4) * (A * D ^ 2) ^ ((p - 3) / 4) * D = 1) = IS_SQUARE A := by
  have e : A * D * (A * D ^ 2) ^ ((p - 3) / 4) * (A * D ^ 2) ^ ((p - 3) / 4) * D = A ^ (p / 2) * D ^ (p - 1) := by
    rw [show p / 2 = 2 * ((p - 3) / 4) + 1 by omega, show p - 1 = 2 * (2 * ((p - 3) / 4) + 1) by omega]; ring
  have f := FiniteField.pow_card_sub_one_eq_one D hD
  have s := FiniteField.isSquare_iff (F := GF p) (by rw [ringChar.eq (GF p) p]; omega) hA
  rw [GF.card] at f s
  rw [e, f, mul_one, Bool.eq_iff_iff, decide_eq_true_iff, ← s, (Claim.sqrt hp A).2.1]

theorem derive_ac {a b x y} (h : S.D .derive_ac [a, b] [x, y]) : (x.f, y.f) = formC E (mix (half a.b, half b.b)) := by
  prog S.common h [S.prims, mix_, abscissa, scaled_radicand, pow2_m3d4, root_and_inverse, finish_affine]
  have good : (ρ 21).m = IS_SQUARE (g E (X0 E + ETA E * -(ρ 2).f ^ 2)) := by
    simp only [*]; exact flag_eq (Admissible.p_mod E) (Claim.no_root E _) (cmov_ne _)
  simp only [← h2, formC, ← minus, ← good]
  rcases c : (ρ 21).m with _ | _
  · simp only [h30, h29, h28, h27, h26, h25, c, h22, h17, h14, h9, h8, CMOV, ↓reduceIte, Bool.false_or, pow_eq_zero_iff two_ne_zero]
  · have := c ▸ h19.2.2
    simp only [h17, h11, h6, h5, h4, CMOV, pow_eq_zero_iff two_ne_zero] at this
    simp only [h30, h29, h28, h27, h26, h25, c, h19.1, h19.2.1, h17, h11, h6, h5, h4, CMOV, ↓reduceIte, Bool.true_or,
      pow_eq_zero_iff two_ne_zero, Bool.true_eq_false, ← this]

theorem derive_c_gcd {a b x y} (h : S.D .derive_c_gcd [a, b] [x, y]) : (x.f, y.f) = formC' E (mix (half a.b, half b.b)) := by
  prog S.common h [S.prims, mix_, nonzero, first_try, choose_element, cneg, pow_p1d4, is_root, signs, assemble_affine]
  have e : (ρ 11).f = (ρ 8).f * (ρ 4).f * (ρ 5).f * (ρ 4).f * (ρ 5).f := by simp only [h11, h10, h9]; ring
  have i : (ρ 16).f = (ρ 8).f * (ρ 4).f * (ρ 5).f * (ρ 14).f * (ρ 12).f := by simp only [h16, h15, h10, h9]; ring
  replace h12 := h12 (by simp only [e, h4, h5, h6, ne_eq, mul_eq_zero, cmov_ne, Claim.no_root, or_self, not_false_eq_true])
  clear h16 h11
  simp only [← h2, formC', SQRT, ← minus, div_eq_mul_inv]
  simp only [*, SQRT, mul_assoc]

theorem derive_d {a b x z} (h : S.D .derive_d [a, b] [x, z]) : (x.f, z.f) = formD E (mix (half a.b, half b.b)) := by
  prog S.common h [S.prims, mix_, first_try, abscissa, other_numerator]
  replace h10 := And.intro (h10.1 (h4.2.2 ▸ Claim.no_root E _)) (h10.2 (h8.2 ▸ Claim.no_root E _))
  simp only [← h2, formD, ← minus]
  simp only [*, S.one]
  generalize IS_SQUARE (g E (X0 E + ETA E * -(ρ 2).f ^ 2)) = c
  cases c <;> rfl

end HashToGroup.Program
