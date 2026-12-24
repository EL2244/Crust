import Proof.Program.Stands
import Spec.Distance
import Spec.Points
import Spec.Baselines
/-! # Two symbols and a root -/
namespace HashToGroup.Program
open Standards HashToGroup Code Baseline
open Rfc9380 (CMOV is_square_iff)

variable {p : ℕ} [NeZero p] [GF.OddPrime p] {E : Weierstrass (GF p)} {L : ℕ} {w : Which} {S : Sem E L w}

/-- D⁴ g(N / D). -/
def quartic (E : Weierstrass (GF p)) : GF p × GF p → GF p := fun (N, D) => D * N * (N ^ 2 - 3 * D ^ 2) + E.b * D ^ 4

theorem quartic_eq {N D : GF p} (h : D ≠ 0) : quartic E (N, D) = g E (N / D) * (D ^ 2) ^ 2 := by
  simp only [quartic, g, numeral]; field_simp

/-- a, or 1 if a = 0. -/
abbrev orOne (a : GF p) : GF p := CMOV a 1 (a = 0)

theorem scaled_rhs {n d e f x r} (h : S.D .scaled_rhs [n, d, e, f] [x, r]) (he : e.f = d.f ^ 2) (hf : f.f = E.b * d.f ^ 4) :
    x.f = d.f * n.f ∧ r.f = orOne (quartic E (n.f, d.f)) := by
  prog S.common h [S.prims, triple, nonzero]
  simp only [*, quartic, and_self]

variable [A : Admissible E]

include A in
theorem isSquare_orOne (a : GF p) : IS_SQUARE (orOne a) = IS_SQUARE a := by
  have := three_lt (E := E)
  by_cases h : a = 0
  · rw [Bool.eq_iff_iff, is_square_iff, is_square_iff]; simp [h, CMOV]
  · simp [h, CMOV]

theorem quartic_lands {C : GF p × GF p} (h : IS_SQUARE (quartic E C)) (c : Bool) :
    Lands E (C.2 * C.1, CNEG (SQRT (orOne (quartic E C))).2 c, C.2 ^ 2)
      (affine (C.2 * C.1, CNEG (SQRT (quartic E C)).2 c, C.2 ^ 2)) := by
  obtain ⟨N, D⟩ := C
  have r := root_sq (E := E) ((isSquare_orOne (E := E) _).trans h)
  by_cases z : D = 0
  · subst z
    refine ⟨?_, by simp [affine, Weierstrass.OnCurve]⟩
    simp only [affine, Stands, zero_mul, zero_pow two_ne_zero, ite_true, true_and, and_true]
    exact fun e => cmov_ne _ (r.symm.trans (by rw [← CNEG_sq _ c, e, zero_pow two_ne_zero]))
  · have : quartic E (N, D) ≠ 0 := quartic_eq (E := E) z ▸ mul_ne_zero (Claim.no_root E _) (by positivity)
    rw [show orOne (quartic E (N, D)) = quartic E (N, D) by simp only [this, CMOV, decide_false, ite_true]] at r ⊢
    refine lands_affine (pow_ne_zero _ z) ?_
    rw [div_pow, CNEG_sq, r, quartic_eq z, show D * N / D ^ 2 = N / D by field_simp]; field_simp

omit A in
theorem isSquare_scaled {a k : GF p} (h : k ≠ 0) : IsSquare (a * k ^ 2) ↔ IsSquare a :=
  ⟨fun ⟨r, e⟩ => ⟨r / k, by field_simp; linear_combination e⟩, fun h => h.mul (.sq k)⟩

omit A in
theorem firstSquare_sq [Fact (3 < p)] {f : GF p × GF p → GF p} {a b c} (h : ¬IsSquare (f a) → ¬IsSquare (f b) → IsSquare (f c)) :
    IS_SQUARE (f (firstSquare f a b c)) := by
  unfold firstSquare
  split_ifs with h₁ h₂
  exacts [h₁, h₂, is_square_iff.2 (h (mt is_square_iff.2 h₁) (mt is_square_iff.2 h₂))]

/-- One of the three candidates is an abscissa, or has the denominator 0. -/
theorem three_candidates {m s d n H : GF p} (hd : d = 1 + 3 * m ^ 2) (hn : n = 1 - 3 * m ^ 2)
    (hH : H = 2 * d * n * (4 * n ^ 2 - 3 * d ^ 2) + E.b * d ^ 4)
    (h₃ : ¬IsSquare (quartic E (2 * d * n * (144 * m ^ 2 * s ^ 2) + (s ^ 2 + H) ^ 2, d ^ 2 * (144 * m ^ 2 * s ^ 2))))
    (h₂ : ¬IsSquare (quartic E (-6 * m * (s ^ 2 - H) - n * (s ^ 2 + H), d * (s ^ 2 + H)))) :
    IsSquare (quartic E (6 * m * (s ^ 2 - H) - n * (s ^ 2 + H), d * (s ^ 2 + H))) := by
  have := three_lt (E := E)
  have ne {N D : GF p} (h : ¬IsSquare (quartic E (N, D))) : D ≠ 0 := fun e => h (by simp [e, quartic])
  have g_eq (x) : g E x = Rfc9380.g (-3) E.b x := by simp only [Rfc9380.g, g, numeral]; ring
  have a := ne h₃; have b := ne h₂
  rw [quartic_eq (by assumption), isSquare_scaled (by positivity), g_eq] at h₃ h₂ ⊢
  simp only [numeral] at *
  rw [show (144 : GF p) = 12 ^ 2 by norm_num] at a h₃
  simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff two_ne_zero, not_or] at a b
  obtain ⟨d0, ⟨k0, m0⟩, s0⟩ := a; obtain ⟨-, b⟩ := b
  generalize hP : s ^ 2 + H = P at *
  convert third_square (u := 2 * n / d) (y := P / (12 * d * m * s)) (by positivity) ?_ (by convert h₃ using 3; field_simp) h₂ using 2
  · field_simp; ring
  · simp only [Rfc9380.g]; field_simp
    have k : n ^ 2 - d ^ 2 = -12 * m ^ 2 := by rw [hd, hn]; ring
    subst hP
    linear_combination 3 * (s ^ 2 + H) ^ 2 * k - 144 * m ^ 2 * s ^ 2 * hH

theorem two_symbols {a b x y z} (h : S.D .two_symbols [a, b] [x, y, z]) :
    Lands E (x.f, y.f, z.f) (twoSymbols E (half a.b) (half b.b)) := by
  prog S.common h [S.prims, triple, scaled_rhs, pow_p1d4, cneg]
  have := three_lt (E := E)
  have d : (ρ 7).f = 1 + 3 * (ρ 2).f ^ 2 := by rw [h7, h6, h4, S.one]
  have n : (ρ 8).f = 1 - 3 * (ρ 2).f ^ 2 := by rw [h8, h6, h4, S.one]
  have H : (ρ 19).f = 2 * (ρ 7).f * (ρ 8).f * (4 * (ρ 8).f ^ 2 - 3 * (ρ 7).f ^ 2) + E.b * (ρ 7).f ^ 4 := by
    rw [h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, S.b]; simp only [small, numeral]; push_cast; ring
  have c₃ : ((ρ 27).f, (ρ 28).f) = (2 * (ρ 7).f * (ρ 8).f * (144 * (ρ 2).f ^ 2 * (ρ 3).f ^ 2) + ((ρ 3).f ^ 2 + (ρ 19).f) ^ 2,
      (ρ 7).f ^ 2 * (144 * (ρ 2).f ^ 2 * (ρ 3).f ^ 2)) := by
    simp only [h28, h27, h26, h25, h24, h23, h22, h20, h10, h9, h5, h4, small, numeral]; push_cast; congr 1 <;> ring
  have c₂ : ((ρ 35).f, (ρ 29).f) = (-6 * (ρ 2).f * ((ρ 3).f ^ 2 - (ρ 19).f) - (ρ 8).f * ((ρ 3).f ^ 2 + (ρ 19).f),
      (ρ 7).f * ((ρ 3).f ^ 2 + (ρ 19).f)) := by
    simp only [h35, h34, h32, h31, h30, h29, h21, h20, h5, small, numeral]; push_cast; congr 1; ring
  have c₁ : ((ρ 33).f, (ρ 29).f) = (6 * (ρ 2).f * ((ρ 3).f ^ 2 - (ρ 19).f) - (ρ 8).f * ((ρ 3).f ^ 2 + (ρ 19).f),
      (ρ 7).f * ((ρ 3).f ^ 2 + (ρ 19).f)) := by
    simp only [h33, h32, h31, h30, h29, h21, h20, h5, small, numeral]; push_cast; congr 1; ring
  obtain ⟨x₃, r₃⟩ := h39 h36 (by rw [h38, h37, h36, S.b]; ring)
  have b : (ρ 43).f = E.b * (ρ 29).f ^ 4 := by rw [h43, h42, h41, S.b]; ring
  obtain ⟨x₂, r₂⟩ := h44 h41 b
  obtain ⟨x₁, r₁⟩ := h46 h41 b
  have s₃ := (h48.1 (r₃ ▸ cmov_ne _)).trans (r₃ ▸ isSquare_orOne (E := E) _)
  have s₂ := (h48.2 (r₂ ▸ cmov_ne _)).trans (r₂ ▸ isSquare_orOne (E := E) _)
  have l := quartic_lands (firstSquare_sq (three_candidates (E := E) (s := (ρ 3).f) d n H)) (odd (ρ 3).f)
  simp only [twoSymbols, ← h2, ← h3, ← d, ← n, ← H]
  convert l using 1; swap; · rfl
  rw [← c₁, ← c₂, ← c₃, firstSquare, ← s₃, ← s₂, h57, h56, h55, h54, h53, h52, h51, h50, x₁, x₂, x₃, r₁, r₂, r₃, h36, h41]
  cases (ρ 48).m <;> cases (ρ 49).m <;> rfl

end HashToGroup.Program
