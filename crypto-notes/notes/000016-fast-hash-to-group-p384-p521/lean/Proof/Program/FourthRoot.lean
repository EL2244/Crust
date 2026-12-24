import Proof.Program.FourthRootField
/-! # fourth_root.c: the projective forms -/
namespace HashToGroup.Program
open Standards Sp800186 HashToGroup HashToGroup.FourthRoot HashToGroup.Code
open Rfc9380 (CMOV)

variable {p : ℕ} [NeZero p] [GF.OddPrime p] {E : Weierstrass (GF p)} {L : ℕ} {w : Which} {S : Sem E L w}

variable (E) in
/-- The constants of the projective forms. -/
structure FR (w : Which) (κ : Cst → GF p) : Prop extends Factor E (κ .FR_KP) (w.pick false true) where
  b : κ .FR_B = FourthRoot.B E
  inv : κ .FR_BINV = BINV E
  k : κ .FR_K = K E
  sqrt2 : κ .SQRT2 = SQRT2
  km : κ .FR_KM = SQRT2 * κ .FR_KP

theorem fr384 : FR E384 .p384 κ384 := by refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem fr521 : FR E521 .p521 κ521 := by refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem radicand {a b u v uu x s} (h : S.D .radicand [a, b] [u, v, uu, x, s]) :
    Start E (half a.b, half b.b) u.f v.f s.f ∧ uu.f = u.f ^ 2 ∧ x.f = X0 E + ETA E * u.f ^ 2 := by
  prog S.common h [S.prims, nonzero, abscissa]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [*]

theorem second_radicand (C : FR E w S.κ) {s l n k kl q} (h : S.D .second_radicand [s] [l, n, k, kl, q]) :
    l.f = 1 - s.f ∧ n.f = (1 - s.f) ^ 2 + 16 * s.f ∧ k.f = K E * s.f * (1 - s.f) ∧ kl.f = k.f * l.f ∧ q.f = q₀ E s.f := by
  prog S.common h [S.prims]
  simp only [*, S.one, C.k, q₀, small, numeral, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

theorem first_point {u uu x y c sq X Y Z} (h : S.D .first_point [u, uu, x, y, c, sq] [X, Y, Z]) (hu : uu.f = u.f ^ 2)
    (hx : x.f = X0 E + ETA E * u.f ^ 2) : (X.f, Y.f, Z.f) = point₁ E u.f c.f y.f sq.m := by
  prog S.common h [S.prims, other_numerator]
  simp only [*, S.one, point₁, Prod.mk.injEq, true_and]
  cases (ρ 5).m <;> simp only [CMOV, if_true, reduceCtorEq, if_false] <;> constructor <;> ring

theorem fourth_root_written (C : FR E w S.κ) {a b x y z} (h : S.D .fourth_root_written [a, b] [x, y, z]) :
    (x.f, y.f, z.f) = MAP E (half a.b, half b.b) := by
  prog S.common h [S.prims, radicand, pow_m7d8, is_root, cneg, other_numerator, point_add]
  obtain ⟨st, hu, hx⟩ := h2
  have q : (ρ 18).f = FourthRoot.B E * q₀ E (ρ 6).f := by
    simp only [*, S.one, C.b, C.k, q₀, small, numeral]
    push_cast; ring
  have r : (ρ 22).f = ((ρ 6).f * (ρ 18).f ^ 2) ^ ((p - 7) / 8) * (ρ 6).f * (ρ 18).f := by
    rw [h22, h21, h20, h19]; ring
  rw [h57, st.map (sq := (ρ 25).m) (z := (ρ 24).f) (r := (ρ 22).f) (by simp only [ROOT, ← q, ← r, h25, h24, h23])]
  clear h22 h24 h25 h57 r q
  simp only [*, point₁, point₂, S.one, S.zero, C.k, C.inv, C.sqrt2, small, numeral]
  congr 1 <;> push_cast <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [mul_assoc] <;> ring

theorem fourth_root_shared (C : FR E w S.κ) {a b x y z} (h : S.D .fourth_root_shared [a, b] [x, y, z]) :
    (x.f, y.f, z.f) = MAP E (half a.b, half b.b) := by
  prog S.common h [S.prims, radicand, second_radicand C, first_point, pow_m7d8, is_root, cneg, point_add]
  obtain ⟨st, hu, hx⟩ := h2
  obtain ⟨hl, hn, hk, hkl, hq⟩ := h7
  have r := C.root (s := (ρ 6).f) (q := q₀ E (ρ 6).f) (r := (ρ 15).f) (by rw [h15, h14, h13, h12, hq]; ring)
  rw [← h16, ← hq, ← h17, ← h18, ← h21, ← h22, hq] at r
  rw [h47, h23 hu hx, st.map r, cneg_mul, C.point₂_shared (by rw [CNEG_sq, h22, h21, h17, h16, hq])]
  clear h15 h18 h22 h47 r
  simp only [*, S.one, S.zero, C.km, small, Nat.cast_ofNat, numeral]

/-- The state that forward_begin leaves. -/
structure Forward (E : Weierstrass (GF p)) (uv : GF p × GF p) (u v uu x s l n k q sq qq c : GF p) : Prop where
  start : Start E uv u v s
  eqs : uu = u ^ 2 ∧ x = X0 E + ETA E * u ^ 2 ∧ l = 1 - s ∧ n = (1 - s) ^ 2 + 16 * s ∧ k = K E * s * (1 - s) ∧
    sq = s * q ∧ qq = q ^ 2 ∧ c = s * q ^ 2
  q_eq : q = q₀ E s

theorem forward_begin (C : FR E w S.κ) {a b u v uu x s l n k q sq qq c}
    (h : S.D .forward_begin [a, b] [u, v, uu, x, s, l, n, k, q, sq, qq, c]) :
    Forward E (half a.b, half b.b) u.f v.f uu.f x.f s.f l.f n.f k.f q.f sq.f qq.f c.f := by
  prog S.common h [S.prims, radicand, second_radicand C]
  refine ⟨h2.1, ?_, ?_⟩ <;> simp only [*, and_self]

variable [Admissible E] (hp : p % 16 = 15) (C : FR E w S.κ)
include hp C

theorem forward_end {u v uu x s l n k q sq qq c r X Y Z}
    (h : S.D .forward_end [u, v, uu, x, s, l, n, k, q, sq, qq, c, r] [X, Y, Z]) {uv}
    (F : Forward E uv u.f v.f uu.f x.f s.f l.f n.f k.f q.f sq.f qq.f c.f) (hr : r.f = c.f ^ ((p + 1) / 8)) :
    Stands (X.f, Y.f, Z.f) (affine (MAP E uv)) := by
  prog S.common h [S.prims, first_point, is_root, cneg, triple, point_add]
  obtain ⟨st, ⟨hu, hx, hl, hn, hk, hsq, hqq, hc⟩, hq⟩ := F
  have q0 : (ρ 8).f ≠ 0 := hq ▸ st.q_ne hp
  obtain ⟨r, e⟩ : ∃ r, r = ((ρ 4).f * (ρ 8).f ^ 2) ^ ((p - 7) / 8) * (ρ 4).f * (ρ 8).f := ⟨_, rfl⟩
  have R := C.root e
  replace hr : (ρ 12).f = r * (ρ 8).f := by rw [hr, hc, e, show (p + 1) / 8 = (p - 7) / 8 + 1 by omega]; ring
  have sq : (ρ 14).m = decide ((r ^ 2 * (ρ 8).f) ^ 2 = (ρ 4).f) := by
    rw [h14, h13, hr, hc, decide_eq_decide, ← mul_left_inj' (b := (ρ 4).f) (pow_ne_zero 2 q0)]
    constructor <;> intro t <;> linear_combination t
  obtain ⟨z, hz⟩ : ∃ z, z = CNEG (r ^ 2 * (ρ 8).f) (w.pick false true) := ⟨_, rfl⟩
  have z' : (ρ 17).f = z * (ρ 8).f := by rw [h17, h13, hr, hz, ← cneg_mul]; congr 1; ring
  rw [← sq, ← hz] at R
  have R' := hq ▸ R
  have : ((ρ 49).f, (ρ 50).f, (ρ 51).f) = times ((ρ 8).f ^ 2 * ((ρ 8).f ^ 5) ^ 2) (MAP E uv) := by
    rw [h49, h19 hu hx, st.map R', ← ADD_times, ← point₁_times, cneg_mul,
      C.point₂_forward hq (by rw [CNEG_sq, hz]) (st.root_sq hp C.toFactor R')]
    clear h14 h17 h49 R R' sq hz hq e
    simp only [*, S.zero, C.km, small, Nat.cast_ofNat, numeral, cneg_mul]
  rw [this]
  exact (stands_MAP hp uv).times (by positivity)

theorem fourth_root_forward {a b x y z} (h : S.D .fourth_root_forward [a, b] [x, y, z]) :
    Stands (x.f, y.f, z.f) (affine (MAP E (half a.b, half b.b))) := by
  prog S.common h [forward_begin C, pow_p1d8, forward_end hp C]
  exact h15 h2 h14

theorem fourth_root_forward_x2 {a b c d x y z x' y' z'}
    (h : S.D .fourth_root_forward_x2 [a, b, c, d] [x, y, z, x', y', z']) :
    Stands (x.f, y.f, z.f) (affine (MAP E (half a.b, half b.b))) ∧
      Stands (x'.f, y'.f, z'.f) (affine (MAP E (half c.b, half d.b))) := by
  prog S.common h [forward_begin C, pow2_p1d8, forward_end hp C]
  exact ⟨h30 h4 h28.1, h33 ‹_› h28.2⟩

end HashToGroup.Program
