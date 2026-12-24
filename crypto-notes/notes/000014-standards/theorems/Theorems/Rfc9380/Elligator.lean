import Theorems.Rfc9380.Rational
import Theorems.Rfc9380.Roots
import Theorems.Rfc7748.Isogeny

/-! 6.7, 6.8, F.3 and G.2: Elligator 2. -/
namespace Standards.Rfc9380
open Rfc7748

section
variable {p m : ℕ} [NeZero p] [GF.OddPrime p] {F : Type} [Field F] [DecidableEq F] [Basis F p m] [Basis.Lawful F]
  {sqrt sqrt' : F → F} {J K Z : F}

/-- 6.7.1: the exceptional case. -/
theorem mod_four_of_exceptional (hZ : ¬is_square Z) {u : F} (e : 1 + Z * u ^ 2 = 0) : q F % 4 = 3 := by
  by_contra n
  obtain ⟨i, hi⟩ := isSquare_neg_one_iff.2 n
  have : u ≠ 0 := by rintro rfl; simp at e
  exact hZ (is_square_iff.2 ⟨i / u, by field_simp; linear_combination e + hi⟩)

/-! `x2 = t * x1` and `gx2 = t * gx1` -/

private def t (Z u : F) : F := if Z * u ^ 2 = -1 then 0 else Z * u ^ 2
private def x1 (J K Z u : F) : F := -(J / K) / (1 + t Z u)
private def gx (J K x : F) : F := x ^ 3 + J / K * x ^ 2 + x / K ^ 2

omit [NeZero p] [GF.OddPrime p] [Basis F p m] [Basis.Lawful F] in
private theorem t_ne (Z u : F) : 1 + t Z u ≠ 0 := by unfold t; grind

omit [NeZero p] [GF.OddPrime p] [Basis F p m] [Basis.Lawful F] in
private theorem x2_eq (J K Z u : F) : -x1 J K Z u - J / K = t Z u * x1 J K Z u := by
  have := t_ne Z u; unfold x1; grind

omit [NeZero p] [GF.OddPrime p] [Basis F p m] [Basis.Lawful F] in
private theorem gx2_eq (J K Z u : F) : gx J K (t Z u * x1 J K Z u) = t Z u * gx J K (x1 J K Z u) := by
  have := x2_eq J K Z u; unfold gx; grind

private theorem gx1_ne (c : Elligator2 J K Z) (u : F) : gx J K (x1 J K Z u) ≠ 0 := fun e => by
  obtain ⟨hJ, hK, -, n⟩ := c.preconditions
  have : x1 J K Z u ≠ 0 := by simp [x1, t_ne, *]
  refine n (is_square_iff.2 ⟨2 * x1 J K Z u + J / K, ?_⟩)
  unfold gx at e; grind

private theorem isSquare_gx2 (c : Elligator2 J K Z) {u g : F} (h : ¬is_square g) : IsSquare (t Z u * g) := by
  unfold t; split
  · simp
  · rw [mul_right_comm]
    exact (isSquare_mul (mt is_square_iff.2 c.criterion) (mt is_square_iff.2 h)).mul (.sq u)

/-- The square of `y` is all that matters. -/
private theorem elligator2_eq (c : Elligator2 J K Z) (s : IsSqrt sqrt) (u : F) {g y : F} {e : Bool}
    (hg : g = gx J K (x1 J K Z u)) (he : e = is_square g) (hy : y ^ 2 = CMOV (t Z u * g) g e) :
    map_to_curve_elligator2 sqrt J K Z u =
      (CMOV (t Z u * x1 J K Z u) (x1 J K Z u) e * K, CMOV y (-y) (e ^^ sgn0 y = 1) * K) := by
  have x : (if -(J / K) * (1 + Z * u ^ 2)⁻¹ = 0 then -(J / K) else -(J / K) * (1 + Z * u ^ 2)⁻¹) = x1 J K Z u := by
    unfold x1 t; grind
  have g0 := hg ▸ gx1_ne c u
  have g2 := hg ▸ gx2_eq J K Z u
  have sign {g : F} (b : Bool) (h : IsSquare g) (h0 : g = 0 → b = false) (hy : y ^ 2 = g) :
      sqrtWithSign sqrt g b = CMOV y (-y) (b ^^ sgn0 y = 1) := by
    have := s.sq h
    refine eq_of_sq_eq (by rw [sqrtWithSign_sq]; grind [CMOV]) ?_
    rw [sgn0_sqrtWithSign _ _ _ (by grind)]
    by_cases y0 : y = 0
    · simp [y0, CMOV, sgn0_zero, h0 (by simp [← hy, y0])]
    · have := sgn0_neg y0
      cases b <;> cases h : sgn0 y <;> simp [CMOV, show (1 : Bool) = true from rfl, *]
  unfold gx at hg g2
  simp only [map_to_curve_elligator2, inv0_eq, x, x2_eq, ← hg, g2, ← he]
  cases e
  · exact congrArg (fun y => (_, y * K)) (sign false (isSquare_gx2 c (by simp [← he])) (fun _ => rfl) hy)
  · exact congrArg (fun y => (_, y * K)) (sign true (is_square_iff.1 he.symm) (absurd · g0) hy)

private theorem root_sq (c : Elligator2 J K Z) (s : IsSqrt sqrt) (u g : F) :
    sqrt (CMOV (t Z u * g) g (is_square g)) ^ 2 = CMOV (t Z u * g) g (is_square g) := s.sq <| by
  cases h : is_square g
  exacts [isSquare_gx2 c (by simp [h]), is_square_iff.1 h]

/-- 6.7.1. -/
theorem elligator2_onCurve (c : Elligator2 J K Z) (s : IsSqrt sqrt) (u : F) :
    Montgomery.OnCurve ⟨J, K⟩ (some (map_to_curve_elligator2 sqrt J K Z u)) := by
  have hy := root_sq c s u (gx J K (x1 J K Z u))
  have := c.preconditions.2.1
  have neg (y : F) (b) : CMOV y (-y) b ^ 2 = y ^ 2 := by cases b <;> simp [CMOV]
  have (x : F) : (x * K) ^ 3 + J * (x * K) ^ 2 + x * K = K ^ 3 * gx J K x := by unfold gx; field_simp
  rw [elligator2_eq c s u rfl rfl hy, Montgomery.OnCurve, this, mul_pow, neg, hy]
  cases is_square (gx J K (x1 J K Z u)) <;> simp [CMOV, gx2_eq] <;> ring

/-- 6.7.1, steps 6 and 7: the roots exist with the signs that are asked for. -/
theorem elligator2_sgn0 (c : Elligator2 J K Z) (s : IsSqrt sqrt) (u : F) :
    let x1 := if 1 + Z * u ^ 2 = 0 then -(J / K) else -(J / K) / (1 + Z * u ^ 2)
    sgn0 ((map_to_curve_elligator2 sqrt J K Z u).2 / K) = is_square (x1 ^ 3 + J / K * x1 ^ 2 + x1 / K ^ 2) := by
  intro x
  have := root_sq c s u (gx J K (x1 J K Z u))
  have := gx1_ne c u
  rw [elligator2_eq c s u rfl rfl (root_sq c s u _), mul_div_cancel_right₀ _ c.preconditions.2.1,
    show x = x1 J K Z u by unfold x x1 t; grind, ← gx]
  generalize gx J K (x1 J K Z u) = g at *
  generalize sqrt _ = y at *
  by_cases y0 : y = 0
  · subst y0; have := sgn0_zero (F := F); grind [CMOV]
  · have := sgn0_neg y0
    cases is_square g <;> cases h : sgn0 y <;> simp [CMOV, show (1 : Bool) = true from rfl, *]

/-- 6.7.1: the result does not depend on `sqrt`. -/
theorem elligator2_congr (c : Elligator2 J K Z) (s : IsSqrt sqrt) (s' : IsSqrt sqrt') :
    map_to_curve_elligator2 sqrt J K Z = map_to_curve_elligator2 sqrt' J K Z := funext fun u =>
  (elligator2_eq c s u rfl rfl (root_sq c s u _)).trans (elligator2_eq c s' u rfl rfl (root_sq c s u _)).symm

/-- 6.8.2. -/
theorem elligator2_edwards_onCurve {E : Edwards F} {rational_map : F × F → F × F} (c : Elligator2 J K Z) (s : IsSqrt sqrt)
    (h : ∀ P, Montgomery.OnCurve ⟨J, K⟩ (some P) → E.OnCurve (rational_map P)) (u : F) :
    E.OnCurve (map_to_curve_elligator2_edwards sqrt J K Z rational_map u) :=
  h _ (elligator2_onCurve c s u)

/-- F.3. -/
theorem F3.elligator2_eq (c : Elligator2 J K Z) (s : IsSqrt sqrt) :
    F3.map_to_curve_elligator2 sqrt J K Z = Rfc9380.map_to_curve_elligator2 sqrt J K Z := funext fun u => by
  have e₁ : CMOV (Z * u ^ 2) 0 (Z * u ^ 2 = -1) = t Z u := CMOV_decide ..
  have e₂ : -(J / K) * (t Z u + 1)⁻¹ = x1 J K Z u := by rw [x1, add_comm, div_eq_mul_inv (-_)]
  have e₃ (x : F) : ((x + J / K) * x + 1 / K ^ 2) * x = gx J K x := by unfold gx; ring
  simp only [F3.map_to_curve_elligator2, inv0_eq, e₁, e₂, e₃, x2_eq]
  exact (Rfc9380.elligator2_eq c s u rfl rfl (root_sq c s u _)).symm

/-! ## G.2 -/

omit [NeZero p] [GF.OddPrime p] [Basis F p m] [Basis.Lawful F] in
private theorem ratios (Z u : F) (hK : K ≠ 0) {xd : F} (h : xd = (1 + t Z u) * K) : xd ≠ 0 ∧ x1 J K Z u = -J / xd ∧
    gx J K (x1 J K Z u) = (-J * K * (-J * K + xd * J) + xd ^ 2) * -J / (xd ^ 2 * xd * K ^ 2) := by
  have := t_ne Z u
  subst h
  refine ⟨by simp [*], ?_, ?_⟩ <;> simp only [gx, x1] <;> field_simp; ring

/-- G.2.5. -/
theorem elligator2_3mod4 (h : q F % 4 = 3) (c : Elligator2 J K (-1)) (s : IsSqrt sqrt) (u : F) :
    (map_to_curve_elligator2_3mod4 J K u h).Represents (map_to_curve_elligator2 sqrt J K (-1) u) := by
  have hK := c.preconditions.2.1
  have e : CMOV (u ^ 2) 0 (u ^ 2 = 1) = -t (-1) u := by unfold t CMOV; grind
  simp only [map_to_curve_elligator2_3mod4, e, sub_neg_eq_add, neg_neg]
  obtain ⟨d, hx, hg⟩ := ratios (J := J) (-1) u hK rfl
  generalize (1 + t (-1) u) * K = xd at *
  generalize (-J * K * (-J * K + xd * J) + xd ^ 2) * -J = n at *
  have v0 : xd ^ 2 * xd * K ^ 2 ≠ 0 := by simp [*]
  generalize xd ^ 2 * xd * K ^ 2 = v at *
  have r := ratio_3mod4 h n v0 rfl
  generalize (v ^ 2 * (n * v)) ^ ((q F - 3) / 4) * (n * v) = y at *
  have := two_ne_zero (F := F)
  rw [← is_square_iff] at r
  refine ⟨d, one_ne_zero, .trans ?_ (elligator2_eq c s u hg.symm (e := y ^ 2 * v = n) (by grind)
    (y := CMOV (CMOV (y * u) 0 (u ^ 2 = 1)) y (y ^ 2 * v = n)) (by unfold t CMOV; grind)).symm⟩
  simp only [Ratios.toAffine, hx, div_one, CMOV_decide]
  grind

/-- G.2.6. -/
theorem elligator2_5mod8 (h : q F % 8 = 5) (c : Elligator2 J K 2) (s : IsSqrt sqrt) (u : F) :
    (map_to_curve_elligator2_5mod8 sqrt J K u h).Represents (map_to_curve_elligator2 sqrt J K 2 u) := by
  have hK := c.preconditions.2.1
  have two := two_ne_zero (F := F)
  have e : 2 * u ^ 2 = t 2 u := (ite_eq_right fun e =>
    by have := mod_four_of_exceptional c.criterion (u := u) (by rw [e]; ring); omega).symm
  have c3 := s.sq (isSquare_neg_one_iff.2 (by omega))
  have c2 : ((2 : F) ^ ((q F + 3) / 8)) ^ 2 = 2 * sqrt (-1) ∨ ((2 : F) ^ ((q F + 3) / 8)) ^ 2 = -(2 * sqrt (-1)) := by
    have := ((pow_half two).resolve_left fun n => c.criterion (is_square_iff.2 n.1)).2
    rw [← sq_eq_sq_iff_eq_or_eq_neg, ← pow_mul, ← pow_mul, show (q F + 3) / 8 * (2 * 2) = (q F - 1) / 2 + 2 by omega,
      pow_add, this, mul_pow, c3, mul_comm]
  simp only [map_to_curve_elligator2_5mod8, e, add_comm (t 2 u)]
  obtain ⟨d, hx, hg⟩ := ratios (J := J) 2 u hK rfl
  generalize (1 + t 2 u) * K = xd at *
  generalize (-J * K * (-J * K + xd * J) + xd ^ 2) * -J = n at *
  have v0 : xd ^ 2 * xd * K ^ 2 ≠ 0 := by simp [*]
  generalize xd ^ 2 * xd * K ^ 2 = v at *
  have r := ratio_5mod8 h n v0 c3 rfl
  generalize ((v ^ 2) ^ 2 * (v ^ 2 * v * n)) ^ ((q F - 5) / 8) * (v ^ 2 * v * n) = y,
    (2 : F) ^ ((q F + 3) / 8) = a, sqrt (-1) = i at *
  rw [← is_square_iff] at r
  generalize h1 : CMOV (y * i) y (y ^ 2 * v = n) = y1
  generalize h2 : CMOV (y * u * a * i) (y * u * a) ((y * u * a) ^ 2 * v = n * t 2 u) = y2
  rw [CMOV_decide] at h1 h2
  have he : decide (y1 ^ 2 * v = n) = is_square (n / v) := by clear * - h1 r c3 two; grind
  refine ⟨d, one_ne_zero, .trans ?_ (elligator2_eq c s u hg.symm he (y := CMOV y2 y1 (y1 ^ 2 * v = n)) ?_).symm⟩
  · simp only [Ratios.toAffine, hx, div_one, CMOV_decide]
    grind
  · have : ¬is_square (n / v) → (y * u * a) ^ 2 * v = n * t 2 u ∨ (y * u * a * i) ^ 2 * v = n * t 2 u := by
      rw [← e]; clear * - r c2 c3; grind
    simp only [CMOV_decide]
    clear * - he h2 v0 this; grind

omit [GF.OddPrime p] [Basis.Lawful F] in
/-- G.2.5: G.2.3 gives identical results where `K = 1`. -/
theorem elligator2_curve448_eq (h : q F % 4 = 3) (J u : F) :
    map_to_curve_elligator2_curve448 J u h = map_to_curve_elligator2_3mod4 J 1 u h := by
  have (x : F) : -J * (-J + (1 - x) * J) = -J * x * -J := by ring
  simp only [map_to_curve_elligator2_curve448, map_to_curve_elligator2_3mod4, mul_one, one_pow, this]

omit [GF.OddPrime p] [Basis.Lawful F] in
/-- G.2.6: so does G.2.1. -/
theorem elligator2_curve25519_eq (h : q F % 8 = 5) (sqrt : F → F) (J u : F) :
    map_to_curve_elligator2_curve25519 sqrt J u h = map_to_curve_elligator2_5mod8 sqrt J 1 u h := by
  have (x : F) : -J * (-J + (x + 1) * J) = J * x * -J := by ring
  simp only [map_to_curve_elligator2_curve25519, map_to_curve_elligator2_5mod8, mul_one, one_pow, this]

/-- G.2.1. -/
theorem elligator2_curve25519 (h : q F % 8 = 5) (c : Elligator2 J 1 2) (s : IsSqrt sqrt) (u : F) :
    (map_to_curve_elligator2_curve25519 sqrt J u h).Represents (map_to_curve_elligator2 sqrt J 1 2 u) :=
  elligator2_curve25519_eq h sqrt J u ▸ elligator2_5mod8 h c s u

/-- G.2.3. -/
theorem elligator2_curve448 (h : q F % 4 = 3) (c : Elligator2 J 1 (-1)) (s : IsSqrt sqrt) (u : F) :
    (map_to_curve_elligator2_curve448 J u h).Represents (map_to_curve_elligator2 sqrt J 1 (-1) u) :=
  elligator2_curve448_eq h J u ▸ elligator2_3mod4 h c s u

end

/-! ## The curves of RFC 7748 -/

set_option exponentiation.threshold 448

instance : Fact (3 < p25519) := ⟨by decide +kernel⟩
instance : Fact (3 < p448) := ⟨by decide +kernel⟩

/-- 8.5, 8.6: the preconditions and the criterion of 6.7.1. -/
theorem curve25519.elligator2 : Elligator2 curve25519.J curve25519.K curve25519.Z := ⟨by decide +kernel, by decide +kernel⟩
theorem curve448.elligator2 : Elligator2 curve448.J curve448.K curve448.Z := ⟨by decide +kernel, by decide +kernel⟩

/-- 6.8.1: the map is an isomorphism of groups, but that it takes the point of order two to the identity. -/
theorem edwards25519.rational_map_eq : ∃ φ : curve25519.Point ≃+ edwards25519.Point,
    ∀ Q st, Q.1 = some st → rational_map st = if 2 • Q = 0 then (0, 1) else (φ Q).1 := by
  have m : edwards25519.Matches curve25519 sqrtMinus486664 := ⟨by decide +kernel, by decide +kernel⟩
  refine ⟨m.addEquiv.symm, ?_⟩
  rintro ⟨_, c⟩ ⟨s, t⟩ rfl
  simp only [← exceptional_iff m c, rational_map, add_eq_zero_iff_eq_neg]
  rfl

open private dual_den_ne from Theorems.Rfc7748.Isogeny in
/-- 6.8.1: the map is a homomorphism of groups, which takes the base point to four times the other. -/
theorem edwards448.rational_map_eq : ∃ ψ : curve448.Point →+ edwards448.Point,
    ψ curve448.base = 4 • edwards448.base ∧ ∀ Q st, Q.1 = some st → rational_map st = (ψ Q).1 := by
  obtain ⟨φ, ψ, hφ, hψ, four, base⟩ := isogeny448
  refine ⟨ψ, base ▸ four _, ?_⟩
  rintro ⟨_, c⟩ ⟨s, t⟩ rfl
  rcases eq_or_ne s 0 with rfl | hs
  · obtain rfl : t = 0 := by simpa [Montgomery.OnCurve, Rfc7748.curve448] using c
    let P : edwards448.Point := ⟨(1, 0), show _ = _ by decide +kernel⟩
    rw [show ⟨_, c⟩ = φ P from Subtype.ext ((hφ P one_ne_zero).trans (congrArg some (by decide +kernel))).symm, four,
      P.four_nsmul_eq_zero.2 (mul_zero _)]
    decide +kernel
  · rw [hψ _ s t rfl hs, rational_map, ite_eq_right (not_or.2 (dual_den_ne c hs))]

/-- 6.8.1: the sign. -/
theorem edwards25519.rational_map_base : rational_map curve25519.P = edwards25519.P := by decide +kernel

/-- 6.8.1: the maps land on the Edwards curves. -/
theorem edwards25519.rational_map_onCurve {P} (c : curve25519.OnCurve (some P)) : E.OnCurve (rational_map P) := by
  obtain ⟨φ, h⟩ := rational_map_eq
  rw [h ⟨_, c⟩ P rfl, show E = edwards25519 from congrArg (Edwards.mk _) (by decide +kernel)]
  split
  exacts [(0 : edwards25519.Point).2, (φ _).2]

theorem edwards448.rational_map_onCurve {P} (c : curve448.OnCurve (some P)) : E.OnCurve (rational_map P) := by
  obtain ⟨ψ, -, h⟩ := rational_map_eq
  exact h ⟨_, c⟩ P rfl ▸ (ψ _).2

private theorem f25519 {sqrt : F25519 → F25519} (s : IsSqrt sqrt) (u : F25519) :
    (map_to_curve_elligator2_curve25519 sqrt curve25519.J u).Represents
      (open curve25519 in map_to_curve_elligator2 (sqrt_ts_ct Z ·) J K Z u) :=
  elligator2_congr curve25519.elligator2 s (isSqrt_ts_ct _) ▸ elligator2_curve25519 _ curve25519.elligator2 s u

private theorem f448 (u : F448) : (map_to_curve_elligator2_curve448 curve448.J u).Represents
    (open curve448 in map_to_curve_elligator2 (sqrt_ts_ct Z ·) J K Z u) :=
  elligator2_curve448 _ curve448.elligator2 (isSqrt_ts_ct _) u

/-- G.2.1, G.2.3: the procedures compute the mappings of the suites. -/
theorem curve25519.f_eq {sqrt : F25519 → F25519} (s : IsSqrt sqrt) (u : F25519) :
    curve25519_XMD_SHA512_ELL2_RO.f u = some (map_to_curve_elligator2_curve25519 sqrt J u).toAffine :=
  congrArg some (f25519 s u).2.2.symm

theorem curve448.f_eq (u : F448) :
    curve448_XOF_SHAKE256_ELL2_RO.f u = some (map_to_curve_elligator2_curve448 J u).toAffine :=
  congrArg some (f448 u).2.2.symm

/-- The last steps of G.2.2 and G.2.4. -/
private theorem exceptional {F : Type} [Field F] [DecidableEq F] {xn xd yn yd x y a b k l : F} (hk : k ≠ 0) (hl : l ≠ 0)
    (h₁ : xn = x * k) (h₂ : xd = a * k) (h₃ : yn = y * l) (h₄ : yd = b * l) :
    Ratios.Represents (CMOV xn 0 (xd * yd = 0), CMOV xd 1 (xd * yd = 0), CMOV yn 1 (xd * yd = 0), CMOV yd 1 (xd * yd = 0))
      (if a = 0 ∨ b = 0 then (0, 1) else (x / a, y / b)) := by
  subst xn xd yn yd
  by_cases h : a = 0 ∨ b = 0
  · rcases h with rfl | rfl <;> simp [Ratios.Represents, Ratios.toAffine, CMOV]
  · simp [Ratios.Represents, Ratios.toAffine, CMOV, not_or.1 h, mul_div_mul_right, *]

/-- G.2.2. -/
theorem elligator2_edwards25519 {sqrt : F25519 → F25519} (s : IsSqrt sqrt) (u : F25519) :
    (map_to_curve_elligator2_edwards25519 sqrt u).Represents (edwards25519_XMD_SHA512_ELL2_RO.f u) := by
  have c1 : sqrtWithSign sqrt (-486664) 0 = sqrtMinus486664 := by
    have := (IsSqrt.sq s ⟨_, (sq _).symm.trans sqrt_sq.1 |>.symm⟩).trans sqrt_sq.1.symm
    exact eq_of_sq_eq ((sqrtWithSign_sq ..).trans this) ((sgn0_sqrtWithSign _ _ _ fun _ => rfl).trans (by decide +kernel))
  obtain ⟨hx, hy, e⟩ := f25519 s u
  simp only [edwards25519_XMD_SHA512_ELL2_RO, map_to_curve_elligator2_edwards]
  erw [← e, map_to_curve_elligator2_edwards25519, c1]
  generalize map_to_curve_elligator2_curve25519 sqrt curve25519.J u = R at hx hy ⊢
  obtain ⟨xn, xd, yn, yd⟩ := R
  simp only [Ratios.toAffine, edwards25519.rational_map, curve25519.toEdwards] at hx hy ⊢
  refine exceptional (mul_ne_zero hx hy) hx ?_ ?_ ?_ ?_ <;> field_simp

/-- G.2.4. -/
theorem elligator2_edwards448 (u : F448) :
    (map_to_curve_elligator2_edwards448 u).Represents (edwards448_XOF_SHAKE256_ELL2_RO.f u) := by
  obtain ⟨hx, hy, e⟩ := f448 u
  simp only [edwards448_XOF_SHAKE256_ELL2_RO, map_to_curve_elligator2_edwards]
  erw [← e, map_to_curve_elligator2_edwards448]
  generalize map_to_curve_elligator2_curve448 curve448.J u = R at hx hy ⊢
  obtain ⟨xn, xd, yn, yd⟩ := R
  simp only [Ratios.toAffine, edwards448.rational_map, curve448.toEdwards448] at hx hy ⊢
  refine exceptional (k := xd ^ 4 * yd ^ 2) (l := xd ^ 5 * yd ^ 2) (by simp [*]) (by simp [*]) ?_ ?_ ?_ ?_ <;>
    field_simp <;> ring

/-- 8.5, 8.6: the nonuniform suites have the same mappings. -/
theorem f_NU_eq : curve25519_XMD_SHA512_ELL2_NU.f = curve25519_XMD_SHA512_ELL2_RO.f ∧
    edwards25519_XMD_SHA512_ELL2_NU.f = edwards25519_XMD_SHA512_ELL2_RO.f ∧
    curve448_XOF_SHAKE256_ELL2_NU.f = curve448_XOF_SHAKE256_ELL2_RO.f ∧
    edwards448_XOF_SHAKE256_ELL2_NU.f = edwards448_XOF_SHAKE256_ELL2_RO.f :=
  have f {F P} (S : Suite F P) (ID encoding) : { S with ID, encoding }.f = S.f := rfl
  ⟨f .., f .., f .., f ..⟩

end Standards.Rfc9380
