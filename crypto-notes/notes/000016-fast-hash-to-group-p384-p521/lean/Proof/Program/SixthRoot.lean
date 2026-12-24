import Proof.Program.SixthField
import Proof.Program.Total
/-! # others.c: the sixth-root map of P-384 -/
namespace HashToGroup.Program
open Standards HashToGroup.SixthRoot HashToGroup.InPower
open Rfc9380 (CMOV)

variable {p : ℕ} [NeZero p] [GF.OddPrime p] {E : Weierstrass (GF p)} {L : ℕ} {w : Which} {S : Sem E L w}
  (U : Unfolds S.D S.κ Gen.own384) (P : Pows12 S.D)
include U

theorem sixth_begin {a b t tt t4 f u v x y} (h : S.D .sixth_begin [a, b] [t, tt, t4, f, u, v, x, y]) :
    (t.f = CMOV (half a.b) 1 (half (p := p) a.b = 0) ∧ u.f = half b.b) ∧ tt.f = t.f ^ 2 ∧ t4.f = t.f ^ 4 ∧
      f.f = 1 - 4 * E.b * t.f ^ 2 + 18 * t.f ^ 4 - 27 * t.f ^ 8 ∧ v.f = u.f ^ 2 ∧ x.f = X0 E + ETA E * u.f ^ 2 ∧
        y.f = g E x.f := by
  prog U h [S.prims, nonzero, total_begin]
  refine ⟨⟨h2 ▸ h3, h4.1⟩, h8, ?_, ?_, h4.2⟩ <;> clear h3 <;> simp only [*, S.one, S.b, small, Nat.cast_ofNat] <;> ring

include P

theorem sixth_root {a b x y z} (h : S.D .sixth_root [a, b] [x, y, z]) : (x.f, y.f, z.f) = MAP E (half a.b, half b.b) := by
  prog U h [S.prims, P, sixth_begin U, is_root, cneg, triple, other_numerator, point_add]
  obtain ⟨⟨ht, hu⟩, h3, h4, h5, h7, h8, h9⟩ := h2
  have A : 2 * (ρ 2).f * (1 - 4 * E.b * (ρ 2).f ^ 2 + 18 * ((ρ 2).f ^ 2) ^ 2 - 27 * ((ρ 2).f ^ 2) ^ 4) = (ρ 11).f := by
    rw [h11, h10, h5]; ring
  have z : (ρ 16).f ^ 3 = (ρ 18).f := by rw [h18, h17]; ring
  simp only [h42, MAP, points, numeral, ← ht, ← hu, A, ← h8, ← h9, ← h12, ← h13, ← h14, ← h15, ← h16, z, ← h19, ← h17]
  clear A z ht hu h8 h9 h11 h12 h13 h17 h18 h19 h42
  simp only [*, S.one]
  congr 1 <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> first | rfl | ring

set_option maxRecDepth 2048 in
theorem sixth_root_inverse_in_power [Admissible E] (hp : p % 12 = 11) (h3N : ¬3 ∣ N E) {a b x y}
    (h : S.D .sixth_root_inverse_in_power [a, b] [x, y]) : (x.f, y.f) = (ALMOST E (half a.b, half b.b)).getD (0, 0) := by
  prog U h [S.prims, P, sixth_begin U, nonzero, is_root, cneg, triple, other_numerator]
  obtain ⟨⟨ht, hu⟩, h3, h4, hf, h7, hx, h9⟩ := h2
  simp only [S.one, S.zero, small, Nat.cast_ofNat] at *
  have t0 : (ρ 2).f ≠ 0 := ht ▸ cmov_ne _
  obtain ⟨ξ, hξ, hI⟩ := icart_eq E hp t0
  rw [← hf] at hξ
  rw [h7] at h11
  have mp : (ρ 22).f = 4 * (ρ 2).f ^ 2 * ((ρ 8).f - 3 * (ρ 2).f ^ 2) ^ 3 - (ρ 5).f := by
    rw [h22, h21, h20, h19, h17, h14, h13, h12, h3]; ring
  have mm : (ρ 28).f = 4 * (ρ 2).f ^ 2 * ((ρ 11).f - 3 * (ρ 2).f ^ 2 * (ρ 6).f ^ 2) ^ 3 - (ρ 5).f * ((ρ 6).f ^ 2) ^ 3 := by
    rw [h28, h27, h26, h25, h24, h23, h21, h18, h16, h15, h13, h12, h7, h3]; ring
  have Bp := branch_p hp ht hξ hI hx h11
  have Bm := branch_m hp ht hξ hI hx h11
  rw [← mp, ← mm, ← h9] at Bp Bm
  rw [← hu]
  by_cases hd : (ρ 29).f = 0
  · have : ALMOST E (half (ρ 0).b, (ρ 6).f) = none := by
      have := mul_eq_zero.1 (h29 ▸ hd)
      cases q : (SQRT (ρ 9).f).1
      · rw [(Bm q).2.2, if_pos (this.resolve_left (Bm q).2.1)]
      · rw [(Bp q).2, if_pos (this.resolve_right (Bp q).1)]
    simp [this, h103, h102, h101, hd, CMOV]
  obtain ⟨p0, m0⟩ := mul_ne_zero_iff.1 (h29 ▸ hd)
  rw [if_neg p0] at Bp
  rw [if_neg m0] at Bm
  -- the power
  have M : (ρ 30).f ≠ 0 := h30 ▸ mul_ne_zero hd (h10 ▸ cmov_ne _)
  have f0 : (ρ 5).f ≠ 0 := hf ▸ radicand_ne E hp h3N t0
  have g0 : (ρ 9).f ≠ 0 := h9 ▸ Claim.no_root E _
  have two : (2 : GF p) ≠ 0 := GF.two_ne_zero'
  have A : (ρ 35).f = (ρ 5).f * (ρ 30).f ^ 2 * (2 * ((ρ 2).f * (ρ 30).f)) := by rw [h35, h34, h33, h32, h31, h21]; ring
  have A0 : (ρ 35).f ≠ 0 := by rw [A]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : GF p, ε = CNEG 1 (!(SQRT (ρ 9).f).1) := ⟨_, rfl⟩
  have sign (t : GF p) : CNEG t (!(SQRT (ρ 9).f).1) = ε * t := by rw [hε, ← cneg_mul, one_mul]
  obtain ⟨z2, z3⟩ := sixth hp E A0 g0 (ρ := 2 * (ρ 2).f * ξ * (ρ 30).f) (z := (ρ 42).f)
    (by rw [A, ← hξ]; ring)
    (by rw [h42, h41, h40, h39, h38, h37, h36, show (p + 1) / 12 = (p - 11) / 12 + 1 by omega]; ring)
  have y2 := sqrt_sq (Admissible.p_mod E) (ρ 9).f
  rw [sign] at z2 z3 y2
  rw [← h36] at z2 z3
  rw [← h37] at z3
  have W := fun i => power (i := i) (by rw [hε, CNEG_sq, one_pow]) y2 hξ A h36 h37 (by rw [h37, h36]; positivity)
    (s := (ρ 40).f) (by rw [h42, h41, h38]) z2 z3 (ik := (ρ 50).f) (by rw [h50, h49, h48, h47, h43])
  have j : (ρ 44).f = ε * (SQRT (ρ 9).f).2 := by rw [h44, h43, h41, h38, (W _ rfl).1]
  have sq : (ρ 45).m = (SQRT (ρ 9).f).1 := by rw [h45, j, ← sign, CNEG_sq]; rfl
  obtain ⟨-, im, xi⟩ := W (ρ 53).f (by rw [h53, h52, h51, h46, sq, sign, h32, h31, h21])
  replace xi : (ρ 55).f = ξ := by rw [h55, h54, h43, xi]
  replace im : (ρ 57).f * ((ρ 22).f * (ρ 28).f * (ρ 10).f) = 1 := by rw [h57, h56, ← h29, ← h30, ← im]; ring
  have x1 : (ρ 61).f = ξ + 3 * (ρ 2).f ^ 2 := by rw [h61, h60, xi, h12, h3]
  have y1 : (ρ 69).f = 3 * (ρ 2).f * (ξ + 3 * (ρ 2).f ^ 2) - (9 * (ρ 2).f ^ 4 + 1) / (2 * (ρ 2).f) := by
    rw [h69, h68, h67, h66, h65, h64, h63, h62, x1, h4, h30, h29]
    rw [h57, h56] at im
    field_simp; linear_combination -(9 * (ρ 2).f ^ 4 + 1) * im
  have fin (a : (ρ 91).f * ((ρ 72).f - (ρ 61).f) = 1) :
      ((ρ 102).f, (ρ 103).f) = chord (ρ 61).f (ρ 69).f (ρ 72).f (ρ 78).f := by
    simp [chord_of_inverse a, h103, h102, h101, h100, h99, h98, h97, h96, h95, h94, h93, h92, hd, CMOV]
  rw [← y1, ← x1] at Bp Bm
  rw [hε] at j
  cases q : (SQRT (ρ 9).f).1 <;> simp only [sq, q, CMOV, if_true, reduceCtorEq, if_false] at h71 h76 h79 h81 h84 h86
  · obtain ⟨u0, -, e⟩ := Bm q
    have u1 : (ρ 10).f = (ρ 6).f := by simp [h10, u0, CMOV]
    have iu : (ρ 58).f = (ρ 6).f⁻¹ := eq_inv_of_mul_eq_one_left (by rw [h58, h29, ← im, u1]; ring)
    have x2 : (ρ 72).f = (ρ 11).f / (ρ 6).f ^ 2 := by rw [h72, h71, h70, h59, iu]; field_simp
    have y2 : (ρ 78).f = (SQRT (ρ 9).f).2 / (ρ 6).f ^ 3 := by
      simp [h78, h77, h76, h75, h74, h59, h46, sq, q, iu, j, CNEG, CMOV]; field_simp
    rw [e, Option.getD_some, ← x2, ← y2]
    refine fin (.trans ?_ im)
    rw [x2, x1, h91, h90, h89, h88, h87, h86, h85, h84, h83, h82, h81, h80, h79, xi, h18, h16, h15, h13, h12, h7, h3, mm, ← hξ]
    field_simp; ring
  · have y2 : (ρ 78).f = CNEG (SQRT (ρ 9).f).2 (odd (ρ 6).f) := by
      simp [h78, h77, h76, h74, h73, h46, sq, q, j, CNEG, CMOV]
    rw [(Bp q).2, Option.getD_some, ← y2, ← h71, ← h72]
    refine fin (.trans ?_ im)
    rw [h72, h71, x1, h91, h90, h89, h88, h87, h86, h85, h84, h83, h82, h81, h80, h79, xi, h17, h14, h13, h12, h3, mp, ← hξ]
    ring

end HashToGroup.Program
