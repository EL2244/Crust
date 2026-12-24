import Theorems.Rfc9380.Field

/-! Sections 6.6.1 to 6.6.3, F.1 and F.2: the mappings for Weierstrass curves. -/
namespace Standards.Rfc9380
variable {p m : ℕ} [NeZero p] [GF.OddPrime p] {F : Type} [Field F] [DecidableEq F] [Basis F p m] [lawful : Basis.Lawful F]
  {sqrt sqrt' : F → F} {A B Z : F}

/-- The last steps of the mappings: `y` or `-y`, by the sign of `u`. -/
private def signed (u y : F) : F := if sgn0 u ≠ sgn0 y then -y else y

omit [GF.OddPrime p] [DecidableEq F] [Basis.Lawful F] in
private theorem signed_sq (u y : F) : signed u y ^ 2 = y ^ 2 := by unfold signed; split <;> simp

omit [DecidableEq F] in
private theorem sgn0_signed (u y : F) (h : signed u y ≠ 0) : sgn0 (signed u y) = sgn0 u := by
  unfold signed at *; split
  · rw [sgn0_neg (by rintro rfl; simp at h)]; revert ‹_ ≠ _›; cases sgn0 u <;> simp
  · simp_all

private theorem signed_congr (u : F) {y z : F} (e : y ^ 2 = z ^ 2) : signed u y = signed u z := by
  have e : signed u y ^ 2 = signed u z ^ 2 := by rw [signed_sq, signed_sq, e]
  by_cases h : signed u y = 0
  · rw [h] at e ⊢; exact (pow_eq_zero_iff (n := 2) (by omega)).1 (by rw [← e]; simp) |>.symm
  · exact eq_of_sq_eq e (by rw [sgn0_signed _ _ h, sgn0_signed _ _ fun h' => h (by simpa [h'] using e)])

omit [GF.OddPrime p] [DecidableEq F] [Basis.Lawful F] in
private theorem CMOV_signed (u y : F) : CMOV (-y) y (sgn0 u = sgn0 y) = signed u y := by simp [CMOV, signed]

omit [DecidableEq F] in
private theorem isSquare_of_mul_sq {x y z : F} (hz : z ≠ 0) (e : x * z ^ 2 = y) (h : IsSquare y) : IsSquare x := by
  obtain ⟨r, rfl⟩ := h; exact ⟨r / z, by field_simp; linear_combination e⟩

omit [DecidableEq F] [Field F] in
private theorem ite_pair (f : F → F) (c : Prop) [Decidable c] (x y : F) :
    (if c then (x, f x) else (y, f y)) = (if c then x else y, f (if c then x else y)) := by split <;> rfl

/-- 6.4: two square roots give the same root with a sign. -/
theorem sqrtWithSign_congr (s : IsSqrt sqrt) (s' : IsSqrt sqrt') {x : F} (hx : IsSquare x) (b : Bool) :
    sqrtWithSign sqrt x b = sqrtWithSign sqrt' x b := by
  have e := (s.sq hx).trans (s'.sq hx).symm
  by_cases h : sqrt x = 0
  · have : sqrt' x = 0 := by simpa [h] using e.symm
    simp [sqrtWithSign, h, this]
  · refine eq_of_sq_eq (by rw [sqrtWithSign_sq, sqrtWithSign_sq, e]) ?_
    rw [sgn0_sqrtWithSign _ _ _ (absurd · h), sgn0_sqrtWithSign _ _ _ fun h' => absurd (by simpa [h'] using e) h]

/-! ## Shallue-van de Woestijne -/

/-- The coordinate `x`, given the constant `c3`. -/
private def svdwX (c3 A B Z u : F) : F :=
  let w := u ^ 2 * g A B Z
  let tv3 := inv0 ((1 - w) * (1 + w))
  let d := u * (1 - w) * tv3 * c3
  if is_square (g A B (-Z / 2 - d)) then -Z / 2 - d else if is_square (g A B (-Z / 2 + d)) then -Z / 2 + d
  else Z + -4 * g A B Z / (3 * Z ^ 2 + 4 * A) * ((1 + w) ^ 2 * tv3) ^ 2

private abbrev c3 (sqrt : F → F) (A B Z : F) := sqrtWithSign sqrt (-g A B Z * (3 * Z ^ 2 + 4 * A)) false

omit [GF.OddPrime p] [Basis.Lawful F] in
private theorem svdw_eq (u : F) : map_to_curve_svdw sqrt A B Z u =
    (svdwX (c3 sqrt A B Z) A B Z u, signed u (sqrt (g A B (svdwX (c3 sqrt A B Z) A B Z u)))) := by
  have (y : F) : (if sgn0 y = 1 then -y else y) = if sgn0 y = false then y else -y := by cases sgn0 y <;> rfl
  simp only [map_to_curve_svdw, this, ite_pair fun x => sqrt (g A B x)]
  rfl

private theorem SvdW.isSquare (c : SvdW A B Z) : IsSquare (-g A B Z * (3 * Z ^ 2 + 4 * A)) := by
  obtain ⟨r, e⟩ := is_square_iff.1 c.criterion3
  have := c.criterion1; have := two_ne_zero (F := F)
  rw [show (4 : F) = 2 * 2 by norm_num] at e ⊢
  exact ⟨2 * g A B Z * r, by field_simp at e; linear_combination g A B Z * e⟩

omit [DecidableEq F] in
include lawful in
/-- One of three values of `g` is a square, since their product is. -/
private theorem isSquare_third {v y : F} (g0 : g A B Z ≠ 0) (h : y ^ 2 * (v ^ 2 + Z * v + Z ^ 2 + A) = -g A B Z)
    (h₁ : ¬IsSquare (g A B v)) (h₂ : ¬IsSquare (g A B (-Z - v))) : IsSquare (g A B (Z + y ^ 2)) := by
  obtain ⟨r, e⟩ := isSquare_mul h₁ h₂
  refine isSquare_of_mul_sq (right_ne_zero_of_mul (h ▸ neg_ne_zero.2 g0)) rfl ⟨r * y, ?_⟩
  rw [show r * y * (r * y) = r * r * y ^ 2 by ring, ← e]
  simp only [g] at *
  generalize y ^ 2 = Y at *
  grind

private theorem isSquare_svdwX (c : SvdW A B Z) {c3 : F} (h3 : c3 ^ 2 = -g A B Z * (3 * Z ^ 2 + 4 * A)) (u : F) :
    IsSquare (g A B (svdwX c3 A B Z u)) := by
  simp only [svdwX]
  split_ifs with h₁ h₂
  · exact is_square_iff.1 h₁
  · exact is_square_iff.1 h₂
  rw [is_square_iff, inv0_eq] at *
  have two := two_ne_zero (F := F); have g0 := c.criterion1
  by_cases h : (1 - u ^ 2 * g A B Z) * (1 + u ^ 2 * g A B Z) = 0
  · have := c.criterion4
    rw [h] at h₁ ⊢
    simp_all [is_square_iff]
  obtain ⟨_, _⟩ := mul_ne_zero_iff.1 h
  have E : 3 * Z ^ 2 + 4 * A ≠ 0 := fun e => c.criterion2 (by simp [e])
  have sq : -4 * g A B Z / (3 * Z ^ 2 + 4 * A) *
        ((1 + u ^ 2 * g A B Z) ^ 2 * ((1 - u ^ 2 * g A B Z) * (1 + u ^ 2 * g A B Z))⁻¹) ^ 2 =
      (2 * (1 + u ^ 2 * g A B Z) * c3 / ((1 - u ^ 2 * g A B Z) * (3 * Z ^ 2 + 4 * A))) ^ 2 := by
    rw [div_pow, mul_pow _ c3, h3]; field_simp; ring
  rw [sq]
  refine isSquare_third g0 ?_ h₁ (by convert h₂ using 3; field_simp; ring)
  rw [← sq, show ∀ d : F, (-Z / 2 - d) ^ 2 + Z * (-Z / 2 - d) + Z ^ 2 + A = d ^ 2 + (3 * Z ^ 2 + 4 * A) / 2 ^ 2 from
    fun d => by field_simp; ring, mul_pow _ c3, h3]
  generalize hw : u ^ 2 * g A B Z = w at *
  generalize g A B Z = G at *
  field_simp
  linear_combination 16 * hw

/-- 6.6.1: the result is on the curve for every `u`. -/
theorem svdw_onCurve (c : SvdW A B Z) (s : IsSqrt sqrt) (u : F) :
    Weierstrass.OnCurve ⟨A, B⟩ (some (map_to_curve_svdw sqrt A B Z u)) := by
  rw [svdw_eq]
  exact (signed_sq ..).trans (s.sq (isSquare_svdwX c ((sqrtWithSign_sq ..).trans (s.sq c.isSquare)) u))

/-- 6.6.1: `y` has the sign of `u`, unless it is 0. -/
theorem svdw_sgn0 (u : F) (h : (map_to_curve_svdw sqrt A B Z u).2 ≠ 0) :
    sgn0 (map_to_curve_svdw sqrt A B Z u).2 = sgn0 u := by
  rw [svdw_eq] at h ⊢; exact sgn0_signed _ _ h

theorem svdw_congr (c : SvdW A B Z) (s : IsSqrt sqrt) (s' : IsSqrt sqrt') :
    map_to_curve_svdw sqrt A B Z = map_to_curve_svdw sqrt' A B Z := funext fun u => by
  have := isSquare_svdwX c ((sqrtWithSign_sq _ _ false).trans (s'.sq c.isSquare)) u
  rw [svdw_eq, svdw_eq, c3, sqrtWithSign_congr s s' c.isSquare, signed_congr u ((s.sq this).trans (s'.sq this).symm)]

omit [GF.OddPrime p] [Basis.Lawful F] in
/-- F.1. -/
theorem F1.svdw_eq : F1.map_to_curve_svdw sqrt A B Z = Rfc9380.map_to_curve_svdw sqrt A B Z := funext fun u => by
  have (x : F) : (x ^ 2 + A) * x + B = g A B x := by simp only [g]; ring
  rw [Rfc9380.svdw_eq]
  simp only [F1.map_to_curve_svdw, this, CMOV_signed]
  generalize h : CMOV (CMOV _ _ _) _ _ = x
  obtain rfl : svdwX (c3 sqrt A B Z) A B Z u = x := by
    have (a b : Bool) (x y z : F) : CMOV (CMOV z x a) y (b && !a) = if a then x else if b then y else z := by
      cases a <;> cases b <;> rfl
    rw [← h, this, add_comm _ Z, mul_comm _ (_ / _)]; rfl
  rfl

/-! ## Simplified SWU -/

private def x1 (A B Z u : F) : F :=
  if Z ^ 2 * u ^ 4 + Z * u ^ 2 = 0 then B / (Z * A) else -B / A * (1 + (Z ^ 2 * u ^ 4 + Z * u ^ 2)⁻¹)

private def sswuX (A B Z u : F) : F := if is_square (g A B (x1 A B Z u)) then x1 A B Z u else Z * u ^ 2 * x1 A B Z u

private theorem sswu_eq (u : F) :
    map_to_curve_simple_swu sqrt A B Z u = (sswuX A B Z u, signed u (sqrt (g A B (sswuX A B Z u)))) := by
  simp only [map_to_curve_simple_swu, inv0_eq, inv_eq_zero, ite_pair fun x => sqrt (x ^ 3 + A * x + B)]
  rfl

private theorem g_x2 (c : SSWU A B Z) {u : F} (h : ¬IsSquare (g A B (x1 A B Z u))) :
    u ≠ 0 ∧ g A B (Z * u ^ 2 * x1 A B Z u) = Z * g A B (x1 A B Z u) * (Z * u ^ 2 * u) ^ 2 := by
  unfold x1 at *
  split_ifs at h ⊢ with e
  · exact absurd (is_square_iff.1 c.criterion4) h
  · have := c.preconditions.1
    refine ⟨by rintro rfl; simp at e, ?_⟩
    generalize hw : (_ + _ : F)⁻¹ = w
    have : w * (Z ^ 2 * u ^ 4 + Z * u ^ 2) = 1 := hw ▸ inv_mul_cancel₀ e
    simp only [g]; field_simp
    grind

private theorem isSquare_sswuX (c : SSWU A B Z) (u : F) : IsSquare (g A B (sswuX A B Z u)) := by
  simp only [sswuX]
  split_ifs with h <;> rw [is_square_iff] at h
  · exact h
  · rw [(g_x2 c h).2]
    exact (isSquare_mul (mt is_square_iff.2 c.criterion1) h).mul (.sq _)

/-- 6.6.2: the result is on the curve for every `u`. -/
theorem sswu_onCurve (c : SSWU A B Z) (s : IsSqrt sqrt) (u : F) :
    Weierstrass.OnCurve ⟨A, B⟩ (some (map_to_curve_simple_swu sqrt A B Z u)) := by
  rw [sswu_eq]; exact (signed_sq ..).trans (s.sq (isSquare_sswuX c u))

/-- 6.6.2: `y` has the sign of `u`, unless it is 0. -/
theorem sswu_sgn0 (u : F) (h : (map_to_curve_simple_swu sqrt A B Z u).2 ≠ 0) :
    sgn0 (map_to_curve_simple_swu sqrt A B Z u).2 = sgn0 u := by
  rw [sswu_eq] at h ⊢; exact sgn0_signed _ _ h

theorem sswu_neg (u : F) : (map_to_curve_simple_swu sqrt A B Z (-u)).1 = (map_to_curve_simple_swu sqrt A B Z u).1 := by
  simp [sswu_eq, sswuX, x1, Even.neg_pow (show Even 4 by decide)]

theorem sswu_congr (c : SSWU A B Z) (s : IsSqrt sqrt) (s' : IsSqrt sqrt') :
    map_to_curve_simple_swu sqrt A B Z = map_to_curve_simple_swu sqrt' A B Z := funext fun u => by
  have := isSquare_sswuX c u
  rw [sswu_eq, sswu_eq, signed_congr u ((s.sq this).trans (s'.sq this).symm)]

/-- 6.6.3. -/
theorem sswu_AB0_onCurve {E : Weierstrass F} {iso_map : F × F → Option (F × F)} (c : SSWU A B Z) (s : IsSqrt sqrt)
    (iso : ∀ P, Weierstrass.OnCurve ⟨A, B⟩ (some P) → E.OnCurve (iso_map P)) (u : F) :
    E.OnCurve (map_to_curve_simple_swu_AB0 sqrt A B Z iso_map u) :=
  iso _ (sswu_onCurve c s u)

/-- F.2 asks `sqrt_ratio` only for ratios that are values of `g`. -/
theorem F2.sswu_eq {sqrt_ratio : F → F → Bool × F} (c : SSWU A B Z) (s : IsSqrt sqrt)
    (r : ∀ x v, v ≠ 0 → IsSqrtRatio Z (g A B x * v) v (sqrt_ratio (g A B x * v) v)) :
    F2.map_to_curve_simple_swu sqrt_ratio A B Z = Rfc9380.map_to_curve_simple_swu sqrt A B Z := funext fun u => by
  have hZ : Z ≠ 0 := fun e => c.criterion1 (is_square_iff.2 (e ▸ .zero))
  obtain ⟨hA, -⟩ := c.preconditions
  simp only [F2.map_to_curve_simple_swu, CMOV_signed]
  rw [show (Z * u ^ 2) ^ 2 + Z * u ^ 2 = Z ^ 2 * u ^ 4 + Z * u ^ 2 by ring]
  generalize h4 : A * CMOV _ _ _ = tv4
  generalize h3 : B * _ = tv3
  obtain ⟨h0, rfl⟩ : tv4 ≠ 0 ∧ tv3 = x1 A B Z u * tv4 := by
    subst h3 h4; unfold x1 CMOV
    by_cases e : Z ^ 2 * u ^ 4 + Z * u ^ 2 = 0
    · simp only [e]; simp [hA, hZ]; field_simp
    · generalize Z ^ 2 * u ^ 4 + Z * u ^ 2 = t at e; simp [e, hA]; field_simp
  have h6 : tv4 ^ 2 * tv4 ≠ 0 := by simpa
  have := r (x1 A B Z u) _ h6
  rw [show _ * (x1 A B Z u * tv4) + B * _ = g A B (x1 A B Z u) * (tv4 ^ 2 * tv4) by simp only [g]; ring,
    Rfc9380.sswu_eq]
  generalize sqrt_ratio _ _ = t at this ⊢
  have sq := s.sq (isSquare_sswuX c u)
  rw [IsSqrtRatio, mul_div_cancel_right₀ _ h6] at this
  unfold sswuX at sq ⊢
  split_ifs at this sq ⊢ with h <;> simp only [this.1, CMOV, reduceCtorEq, ite_true, ite_false]
  · rw [mul_div_cancel_right₀ _ h0, signed_congr u (this.2.trans sq.symm)]
  · rw [← mul_assoc, mul_div_cancel_right₀ _ h0, signed_congr u (z := sqrt _) ?_]
    rw [sq, (g_x2 c (mt is_square_iff.2 h)).2, mul_pow, this.2]; ring

end Standards.Rfc9380
