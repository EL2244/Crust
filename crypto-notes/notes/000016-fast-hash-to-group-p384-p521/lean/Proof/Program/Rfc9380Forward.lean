import Proof.Program.Rfc9380
/-! # The sum of two maps with one inversion after the powers -/
namespace HashToGroup.Program
open Standards HashToGroup Code Baseline
open Rfc9380 (CMOV IsSqrt)

variable {p : ℕ} [NeZero p] [GF.OddPrime p] {E : Weierstrass (GF p)} {L : ℕ} {w : Which}

/-- The sum from a slope l, of the tangent for equal abscissas and of the chord otherwise. -/
theorem add_slope {x₀ y₀ x₁ y₁ l : GF p} (hy : 2 * y₀ ≠ 0)
    (h : if x₀ = x₁ then l * (2 * y₀) = 3 * x₀ ^ 2 + E.a else l * (x₀ - x₁) = y₀ - y₁) :
    E.add (some (x₀, y₀)) (some (x₁, y₁)) =
      if x₀ = x₁ ∧ y₀ + y₁ = 0 then none else some (l ^ 2 - x₀ - x₁, l * (x₀ - (l ^ 2 - x₀ - x₁)) - y₀) := by
  have e : (if x₀ = x₁ then (3 * x₀ ^ 2 + E.a) / (2 * y₀) else (y₁ - y₀) / (x₁ - x₀)) = l := by
    split_ifs at h ⊢ with e
    · rw [div_eq_iff hy, h]
    · rw [div_eq_iff (sub_ne_zero.2 (Ne.symm e))]; linear_combination h
  simp only [Weierstrass.add, numeral, e, add_eq_zero_iff_eq_neg]

variable [A : Admissible E] {S : Sem E L w} {Z : GF p} {sqrt : GF p → GF p} (C : Swu E w S.κ Z) (s : IsSqrt sqrt)

/-- The point with numerators X over xd and, up to the sign that u fixes, Y over xd². -/
def scaled (u xd X Y : GF p) : GF p × GF p := (X / xd, CNEG (Y / xd ^ 2) (odd u != odd (Y / xd ^ 2)))

include C s

/-- With k = (p − 3)/4, the root r = (n xd)^(k + 1) is n π xd² for π = (n xd)^k / xd, which is c^k up to sign. -/
theorem sswu_numerators {u zuu xn xd dd n d c a r X Y} (h : S.D .sswu_numerators [u, zuu, xn, xd, dd, n, d, c, a, r] [X, Y])
    {u'} (B : Begun E Z u' u.f zuu.f xn.f xd.f dd.f n.f d.f c.f) (ha : a.f = n.f * xd.f) (hr : r.f = (SQRT a.f).2) :
    sswu E sqrt Z u' = some (scaled u.f xd.f X.f Y.f) ∧ Y.f ≠ 0 := by
  prog S.common h [S.prims, is_root]
  have := A.p_mod
  have z := B.ne C
  obtain ⟨k, hk⟩ : ∃ k, k = (p - 3) / 4 := ⟨_, rfl⟩
  have π : Power (ρ 7).f ((ρ 8).f ^ k / (ρ 3).f) := ⟨((ρ 3).f ^ ((p - 1) / 2))⁻¹, by rw [inv_pow, sign_sq (E := E) z, inv_one], by
    rw [show (p - 1) / 2 = 2 * k + 1 by omega, ← hk, B.hc, B.hd, B.hdd, ha]; field_simp; ring⟩
  have r : Root (ρ 5).f (ρ 6).f ((ρ 8).f ^ k / (ρ 3).f) ((ρ 9).f / (ρ 3).f ^ 2) (ρ 10).m := by
    refine ⟨?_, ?_⟩
    · rw [hr, SQRT, show (p + 1) / 4 = k + 1 by omega, pow_succ _ k, ha]; field_simp
    · rw [h10, ha, B.hd, B.hdd, show ((ρ 9).f / (ρ 3).f ^ 2) ^ 2 * ((ρ 3).f ^ 2 * (ρ 3).f) = (ρ 9).f ^ 2 / (ρ 3).f by field_simp]
      simp only [eq_div_iff z, eq_comm]
  have P : sswu E sqrt Z u' = some (scaled (ρ 0).f (ρ 3).f (ρ 12).f (ρ 16).f) := by
    rw [B.ends C s π r (y := (ρ 16).f / (ρ 3).f ^ 2), h12, h11, scaled]
    rw [h16, h15, h14, h13]
    cases (ρ 10).m <;> simp [CMOV, mul_div_assoc, div_mul_eq_mul_div]
  refine ⟨P, fun e => Claim.no_root E ((ρ 12).f / (ρ 3).f) ?_⟩
  have o := P ▸ sswu_onCurve C s u'
  rw [← g_eq]
  simpa [scaled, e, Weierstrass.OnCurve, CNEG, CMOV, Rfc9380.g] using o.symm

omit C s A in
theorem sswu_scale {u zuu xn xd dd n d c X Y i x y f} (h : S.D .sswu_scale [u, zuu, xn, xd, dd, n, d, c, X, Y, i] [x, y, f])
    (hi : i.f = xd.f⁻¹) : y.f = Y.f / xd.f ^ 2 ∧ scaled u.f xd.f X.f Y.f = (x.f, CNEG y.f f.m) := by
  prog S.common h [S.prims]
  simp only [*, scaled, div_eq_mul_inv, inv_pow, and_self]

theorem sswu_hash_forward {a b x y} (h : S.D .sswu_hash_forward [a, b] [x, y]) :
    (x.f, y.f) = (sswuTwice E sqrt Z (wide a) (wide b)).getD (0, 0) := by
  prog S.common h [S.prims, cneg, triple, sswu_begin C, pow2_p1d4, sswu_numerators C s, sswu_scale]
  have := three_lt (E := E)
  have two : (2 : GF p) ≠ 0 := Rfc9380.two_ne_zero
  have n₀ := h2.ne C; have n₁ := h10.ne C
  obtain ⟨P₀, Y₀⟩ := h22 h2 h18 h20.1
  obtain ⟨P₁, -⟩ := h24 h10 h19 h20.2
  have den : (ρ 31).f ≠ 0 := by
    rw [h31, h29, h30, ← two_mul]
    by_cases z : (ρ 28).f = 0 <;> simp [CMOV, z, two, Y₀]
  have i := h34 (by rw [h33, h32]; positivity)
  obtain ⟨y₀, Q₀⟩ := h39 (by rw [h37, h35, i, h33, h32]; field_simp)
  obtain ⟨-, Q₁⟩ := h42 (by rw [h38, h35, i, h33, h32]; field_simp)
  have x₀ : (ρ 22).f / (ρ 5).f = (ρ 39).f := congrArg Prod.fst Q₀
  have x₁ : (ρ 24).f / (ρ 13).f = (ρ 42).f := congrArg Prod.fst Q₁
  have d : (ρ 28).f = ((ρ 39).f - (ρ 42).f) * ((ρ 5).f * (ρ 13).f) := by rw [h28, h27, h26, ← x₀, ← x₁]; field_simp
  have e : (ρ 29).m = decide ((ρ 39).f = (ρ 42).f) := by simp [h29, d, n₀, n₁, sub_eq_zero]
  have l : (ρ 57).f * (ρ 31).f = (ρ 54).f * (ρ 55).f := by rw [h57, h56, h36, i, h33, h32]; field_simp
  rw [h54, h55, h53, h52, h51, h50, h49, h32, h31, h30, h2.hdd, S.one, d, e] at l
  rw [sswuTwice, P₀, P₁, Q₀, Q₁, ← h45, ← h46, ← h47, ← h48, add_slope (l := (ρ 57).f), h69, h68, h67, h66, h65, h64, h63, h62,
    h61, h60, h59, h58, e, S.zero]
  · by_cases u : (ρ 39).f = (ρ 42).f <;> by_cases v : (ρ 47).f + (ρ 48).f = 0 <;> simp [CMOV, u, v]
  · rw [h47, h45, y₀]; cases (ρ 41).m <;> simp [CNEG, CMOV, two, Y₀, n₀]
  split_ifs with u <;> simp only [u, decide_true, decide_false, CMOV, reduceCtorEq, ite_true, ite_false] at l
  · rw [h47, h45, y₀, A.a_eq, numeral, u]
    revert l
    cases (ρ 41).m <;> simp only [CNEG, CMOV, reduceCtorEq, ite_true, ite_false] <;> intro l <;> field_simp
    · linear_combination l
    · linear_combination -l
  · exact mul_right_cancel₀ (mul_ne_zero n₀ n₁) (by linear_combination l)

end HashToGroup.Program
