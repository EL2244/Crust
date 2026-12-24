import Proof.Program.Stands
import Spec.Distance
import Spec.Points
import Spec.Baselines
import Theorems.Rfc9380.Parameters
/-! # rfc9380.c computes the simplified SWU map and the sum of two -/
namespace HashToGroup.Program
open Standards HashToGroup Code Baseline
open Rfc9380 (CMOV q SSWU IsSqrt IsSqrtRatio F2.sswu_eq map_to_curve_simple_swu is_square_iff)
open Rfc8017 (OS2IP)

variable {p : ℕ} [NeZero p] [GF.OddPrime p] {E : Weierstrass (GF p)} {L : ℕ} {w : Which}

/-- The constants of the map. -/
structure Swu (E : Weierstrass (GF p)) (w : Which) (κ : Cst → GF p) (Z : GF p) : Prop where
  criteria : SSWU E.a E.b Z
  small : GF.ofNat p (w.pick 12 4) = -Z
  c1 : κ .SSWU_C1 = -Z
  c2 : κ .SSWU_C2 ^ 2 = -Z

theorem swu384 : Swu E384 .p384 κ384 Rfc9380.P384.Z :=
  ⟨by rw [E384, ← Rfc9380.curves_eq.2.1]; exact Rfc9380.P384.recommended.criteria,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem swu521 : Swu E521 .p521 κ521 Rfc9380.P521.Z :=
  ⟨by rw [E521, ← Rfc9380.curves_eq.2.2.1]; exact Rfc9380.P521.recommended.criteria,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The element of a wide input. -/
abbrev wide (a : Val (GF p)) : GF p := .ofNat p (OS2IP a.b)

/-- The state of the map at u: lines 1 to 16 of appendix F.2. -/
structure Begun (E : Weierstrass (GF p)) (Z u' u zuu xn xd dd n d c : GF p) : Prop where
  hu : u = u'
  hzuu : zuu = Z * u ^ 2
  hxn : xn = E.b * (zuu ^ 2 + zuu + 1)
  hxd : xd = E.a * CMOV Z (-(zuu ^ 2 + zuu)) (zuu ^ 2 + zuu ≠ 0)
  hdd : dd = xd ^ 2
  hd : d = dd * xd
  hn : n = (xn ^ 2 + E.a * dd) * xn + E.b * d
  hc : c = n * d

/-- The power, up to its sign. -/
def Power (c π : GF p) : Prop := ∃ ε, ε ^ 2 = 1 ∧ π = ε * c ^ ((p - 3) / 4)

/-- The result of sswu_root. -/
def Root (n d π y : GF p) (sq : Bool) : Prop := y = n * π ∧ sq = decide (n = y ^ 2 * d)

variable [A : Admissible E] {S : Sem E L w} {Z : GF p} {sqrt : GF p → GF p}

include A in
theorem power_sq {c π : GF p} (h : Power c π) (hc : c ≠ 0) : π ^ 2 * c = if IsSquare c then 1 else -1 := by
  have := three_lt (E := E); have := A.p_mod
  obtain ⟨ε, e, rfl⟩ := h
  have k : (ε * c ^ ((p - 3) / 4)) ^ 2 * c = c ^ ((q (GF p) - 1) / 2) := by
    rw [mul_pow, e, one_mul, ← pow_mul, ← pow_succ, q, pow_one]; congr 1; omega
  obtain h | h := Rfc9380.pow_half hc <;> simp only [k, h, ite_true, ite_false]

include A in
theorem sign_sq {e : GF p} (he : e ≠ 0) : (e ^ ((p - 1) / 2)) ^ 2 = 1 := by
  have := three_lt (E := E)
  obtain h | h := Rfc9380.pow_half he <;> rw [q, pow_one] at h <;> simp [h]

theorem g_eq (x : GF p) : Rfc9380.g E.a E.b x = g E x := by simp only [Rfc9380.g, g, A.a_eq, numeral]; ring

/-- The root of g(x) v / v, and whether there is one. -/
theorem root_ratio {x v π y : GF p} {sq} (hv : v ≠ 0) (hπ : Power (g E x * v * v) π) (r : Root (g E x * v) v π y sq) :
    sq = decide (IsSquare (g E x)) ∧ y ^ 2 = CNEG (g E x) (!sq) ∧ CNEG (π * y) (!sq) * v = 1 := by
  have := three_lt (E := E)
  have g0 := Claim.no_root E x
  have k := power_sq (E := E) hπ (by positivity)
  have i : IsSquare (g E x * v * v) ↔ IsSquare (g E x) :=
    ⟨fun ⟨r, e⟩ => ⟨r / v, by field_simp; linear_combination e⟩, fun h => by rw [mul_assoc]; exact h.mul (.mul_self v)⟩
  obtain ⟨rfl, rfl⟩ := r
  simp only [i] at k
  split_ifs at k with h
  · have : g E x * v = (g E x * v * π) ^ 2 * v := by linear_combination -g E x * v * k
    simp only [← this, h, decide_true, CNEG, CMOV, Bool.not_true, ite_true, true_and]
    exact ⟨by linear_combination g E x * k, by linear_combination k⟩
  · have : g E x * v ≠ (g E x * v * π) ^ 2 * v := fun e =>
      mul_ne_zero Rfc9380.two_ne_zero (mul_ne_zero g0 hv) (by linear_combination e + g E x * v * k)
    simp only [this, h, decide_false, CNEG, CMOV, Bool.not_false, reduceCtorEq, ite_false, true_and]
    exact ⟨by linear_combination g E x * k, by linear_combination -k⟩

section
variable {κ : Cst → GF p} (C : Swu E w κ Z) {u' u zuu xn xd dd n d c : GF p} (B : Begun E Z u' u zuu xn xd dd n d c)
include C B

theorem Begun.ne : xd ≠ 0 := by
  have := three_lt (E := E)
  have hZ : Z ≠ 0 := fun e => C.criteria.criterion1 (is_square_iff.2 (e ▸ .zero))
  rw [B.hxd]
  refine mul_ne_zero C.criteria.preconditions.1 ?_
  by_cases e : zuu ^ 2 + zuu = 0
  · simp [CMOV, e, hZ]
  · generalize zuu ^ 2 + zuu = t at e; simp [CMOV, e]

theorem Begun.g : n = g E (xn / xd) * d := by
  have := B.ne C
  rw [B.hn, B.hd, B.hdd, ← g_eq, Rfc9380.g]; field_simp

theorem Begun.root {π y sq} (hπ : Power c π) (r : Root n d π y sq) :
    sq = decide (IsSquare (HashToGroup.g E (xn / xd))) ∧ y ^ 2 = CNEG (HashToGroup.g E (xn / xd)) (!sq) ∧
      CNEG (π * y) (!sq) * d = 1 :=
  root_ratio (by have := B.ne C; rw [B.hd, B.hdd]; positivity) (B.g C ▸ B.hc ▸ hπ) (B.g C ▸ r)

theorem Begun.candidates : sswuCandidates E Z u' = [xn / xd, zuu * xn / xd] := by
  have := three_lt (E := E)
  have := B.ne C
  have e : Z ^ 2 * u' ^ 4 + Z * u' ^ 2 = zuu ^ 2 + zuu := by rw [B.hzuu, B.hu]; ring
  simp only [sswuCandidates, e, mul_div_assoc zuu]
  rw [show Z * u' ^ 2 = zuu by rw [B.hzuu, B.hu]]
  congr 3 <;> rw [B.hxn, B.hxd, A.a_eq] <;> generalize zuu ^ 2 + zuu = t <;> by_cases t = 0 <;> simp [CMOV, *]

/-- Lines 17 to 26. -/
theorem Begun.ends (s : IsSqrt sqrt) {π y1 sq} (hπ : Power c π) (r : Root n d π y1 sq) {y}
    (hy : y = CMOV (zuu * u * (y1 * κ .SSWU_C2)) y1 sq) :
    sswu E sqrt Z u' = some (CMOV (zuu * xn) xn sq / xd, CNEG y (odd u != odd y)) := by
  have := three_lt (E := E)
  obtain ⟨ε, e, hπ⟩ := hπ
  let ratio (n d : GF p) : Bool × GF p :=
    let y := n * (ε * (n * d) ^ ((p - 3) / 4))
    (n = y ^ 2 * d, CMOV (y * κ .SSWU_C2) y (n = y ^ 2 * d))
  have k := F2.sswu_eq (sqrt_ratio := ratio) C.criteria s fun x v hv => by
    obtain ⟨a, b, -⟩ := root_ratio (E := E) (x := x) hv ⟨ε, e, rfl⟩ ⟨rfl, rfl⟩
    simp only [ratio, IsSqrtRatio, g_eq, mul_div_cancel_right₀ _ hv, is_square_iff, a] at b ⊢
    split_ifs with h <;> simp only [h, decide_true, decide_false, CMOV, CNEG] at b ⊢
    · simpa using b
    · simp only [ite_true, true_and, mul_pow _ (κ _), C.c2, b]; simp [mul_comm]
  obtain ⟨rfl, rfl⟩ := r
  rw [sswu, ← k]
  simp only [Rfc9380.F2.map_to_curve_simple_swu, ← B.hu, ← B.hzuu, ← B.hxn, ← B.hxd, ← B.hdd, ← B.hd, ← B.hn, ratio, ← B.hc, ← hπ,
    Rfc9380.sgn0_m_eq_1_eq]
  generalize decide (n = _) = sq at *
  have : CMOV (zuu * u * CMOV (n * π * κ .SSWU_C2) (n * π) sq) (CMOV (n * π * κ .SSWU_C2) (n * π) sq) sq = y := by
    cases sq <;> exact hy.symm
  rw [this]
  cases Rfc9380.sgn0 u <;> cases Rfc9380.sgn0 y <;> rfl

end

variable (C : Swu E w S.κ Z) (s : IsSqrt sqrt)
include C

theorem sswu_begin {a u zuu xn xd dd n d c} (h : S.D .sswu_begin [a] [u, zuu, xn, xd, dd, n, d, c]) :
    Begun E Z (wide a) u.f zuu.f xn.f xd.f dd.f n.f d.f c.f := by
  prog S.common h [S.prims, triple]
  have e : (ρ 3).f = -(ρ 4).f := by rw [h4, neg_neg]
  have k : (ρ 6).f = (ρ 4).f ^ 2 + (ρ 4).f := by rw [h6, h5, e]; ring
  refine ⟨h1, by rw [h4, h3, h2, C.small]; ring, by rw [h8, h7, k, S.b, S.one], ?_, h12, h13, ?_, h20⟩
  · rw [h11, h10, h9, ← k, A.a_eq, C.c1]
    by_cases z : (ρ 6).f = 0 <;> simp [CMOV, z, numeral]
  · rw [h19, h18, h17, h16, h15, h14, S.b, A.a_eq, numeral]; ring

omit C A in
theorem sswu_root {u zuu xn xd dd n d c π y sq} (h : S.D .sswu_root [u, zuu, xn, xd, dd, n, d, c, π] [y, sq]) :
    Root n.f d.f π.f y.f sq.m := by
  prog S.common h [S.prims, equal]
  exact ⟨h9, by rw [h12, h11, h10]⟩

include s

theorem sswu_end {u zuu xn xd dd n d c y1 sq x y} (h : S.D .sswu_end [u, zuu, xn, xd, dd, n, d, c, y1, sq] [x, y]) {u' π}
    (B : Begun E Z u' u.f zuu.f xn.f xd.f dd.f n.f d.f c.f) (hπ : Power c.f π) (r : Root n.f d.f π y1.f sq.m) :
    x.f = CMOV (zuu.f * xn.f) xn.f sq.m ∧ sswu E sqrt Z u' = some (x.f / xd.f, y.f) := by
  prog S.common h [S.prims, cneg]
  rw [B.ends C s hπ r rfl]
  simp only [*, and_self]

omit C s in
theorem sswu_onCurve (C : Swu E w S.κ Z) (s : IsSqrt sqrt) (u) : E.OnCurve (sswu E sqrt Z u) :=
  have := three_lt (E := E); Rfc9380.sswu_onCurve C.criteria s u

theorem sswu_point {u zuu xn xd dd n d c π x y z} (h : S.D .sswu_point [u, zuu, xn, xd, dd, n, d, c, π] [x, y, z]) {u'}
    (B : Begun E Z u' u.f zuu.f xn.f xd.f dd.f n.f d.f c.f) (hπ : π.f = c.f ^ ((p - 3) / 4)) :
    Lands E (x.f, y.f, z.f) (sswu E sqrt Z u') := by
  prog S.common h [S.prims, sswu_root, sswu_end C s]
  refine ⟨?_, sswu_onCurve C s _⟩
  rw [(h11 B ⟨1, by simp, by simp [hπ]⟩ h9).2, h13, h14]
  exact ⟨(div_mul_cancel₀ _ (B.ne C)).symm, rfl, B.ne C⟩

theorem sswu_affine {u zuu xn xd dd n d c π y1 sq x y} (h : S.D .sswu_affine [u, zuu, xn, xd, dd, n, d, c, π, y1, sq] [x, y]) {u'}
    (B : Begun E Z u' u.f zuu.f xn.f xd.f dd.f n.f d.f c.f) (hπ : Power c.f π.f) (r : Root n.f d.f π.f y1.f sq.m) :
    x.f = CMOV (zuu.f * xn.f) xn.f sq.m / xd.f ∧ sswu E sqrt Z u' = some (x.f, y.f) := by
  prog S.common h [S.prims, cneg, sswu_end C s]
  obtain ⟨a, b⟩ := h11 B hπ r
  have e : (ρ 17).f = (ρ 11).f / (ρ 3).f := by
    have := (B.root C hπ r).2.2
    rw [B.hd] at this
    rw [h17, h16, h15, h14, h13, eq_div_iff (B.ne C)]; linear_combination (ρ 11).f * this
  rw [e, b, a]; exact ⟨rfl, rfl⟩

theorem sswu_encode {a x y z} (h : S.D .sswu_encode [a] [x, y, z]) : Lands E (x.f, y.f, z.f) (sswu E sqrt Z (wide a)) := by
  prog S.common h [sswu_begin C, pow_m3d4, sswu_point C s]
  exact h10 h1 h9

theorem sswu_encode_inverse_in_power {a x y} (h : S.D .sswu_encode_inverse_in_power [a] [x, y]) :
    sswu E sqrt Z (wide a) = some (x.f, y.f) := by
  prog S.common h [sswu_begin C, pow_m3d4, sswu_root, sswu_affine C s]
  exact (h12 h1 ⟨1, by simp, by simp [h9]⟩ h10).2

theorem sswu_hash {a b x y z} (h : S.D .sswu_hash [a, b] [x, y, z]) :
    Lands E (x.f, y.f, z.f) (sswuTwice E sqrt Z (wide a) (wide b)) := by
  prog S.common h [sswu_begin C, pow2_m3d4, sswu_point C s]
  exact .add h26 (h20 h2 h18.1) (h23 h10 h18.2)

theorem sswu_hash_serial {a b x y z} (h : S.D .sswu_hash_serial [a, b] [x, y, z]) :
    Lands E (x.f, y.f, z.f) (sswuTwice E sqrt Z (wide a) (wide b)) := by
  prog S.common h [sswu_encode C s]
  exact .add h8 h2 h5

end HashToGroup.Program
