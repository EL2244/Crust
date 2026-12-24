import Theorems.Rfc9496.Common

/-! Section 5. -/
namespace Standards.Rfc9496.decaf448
open Rfc7748 Edwards
set_option exponentiation.threshold 448

theorem constants : D = edwards448.d ∧ D = -39081 ∧ ONE_MINUS_D = 1 - D ∧ ONE_MINUS_TWO_D = 1 - 2 * D ∧
    SQRT_MINUS_D ^ 2 = -D ∧ SQRT_MINUS_D * INVSQRT_MINUS_D = 1 ∧ l = edwards448.order ∧ 4 ∣ p448 - 3 := by decide +kernel

private theorem two : (2 : F) ≠ 0 := GF.two_ne_zero'
private theorem abs_zero : CT_ABS (0 : F) = 0 := by decide +kernel
private theorem onCurve_iff {x y : F} : edwards448.OnCurve (x, y) ↔ 1 * x ^ 2 + y ^ 2 = 1 + D * x ^ 2 * y ^ 2 := by
  rw [constants.1]; rfl
private theorem not_sq' {s t : F} (hs : s ≠ 0) : D * s ^ 2 ≠ t ^ 2 := constants.1 ▸ not_sq (E := edwards448) hs
private theorem one_add_sq (s : F) : 1 + s ^ 2 ≠ 0 := fun e =>
  GF.not_isSquare (x := (-1 : F)) (by decide +kernel) ⟨s, by linear_combination -e⟩
private theorem quartic (s : F) : (1 + s ^ 2) ^ 2 - 4 * D * s ^ 2 ≠ 0 := fun e => by
  rcases eq_or_ne s 0 with rfl | h
  · simp at e
  · exact not_sq' (s := 2 * s) (t := 1 + s ^ 2) (mul_ne_zero two h) (by linear_combination -e)
private theorem isEven_iff' (P : edwards448.Point) :
    IsSquare ((1 - D) * (1 - P.1.2 ^ 2)) ↔ ∃ Q, 2 • Q = P :=
  constants.1 ▸ isEven_iff (R := ⟨(1, 0), by simp [onCurve_iff]⟩)
    (GF.not_isSquare (x := (edwards448.a - edwards448.d) * (1 - 0 ^ 2)) (by decide +kernel)) P

theorem SQRT_RATIO_M1_spec (u v : F) : IsSqrtRatio (-1) u v (SQRT_RATIO_M1 u v) := by
  have := two
  by_cases hu : u = 0
  · have : SQRT_RATIO_M1 u v = (true, 0) := by simp [SQRT_RATIO_M1, hu, CT_EQ, abs_zero]
    rw [this]; constructor <;> simp [hu]; decide +kernel
  by_cases hv : v = 0
  · have : SQRT_RATIO_M1 u v = (false, 0) := by
      simp [SQRT_RATIO_M1, hv, CT_EQ, abs_zero, Ne.symm hu, show (p448 - 3) / 4 ≠ 0 by decide +kernel]
    rw [this]; constructor <;> simp [hu, hv]; decide +kernel
  obtain ⟨r, hr⟩ : ∃ r, r = u * (u * v) ^ ((p448 - 3) / 4) := ⟨_, rfl⟩
  have check : v * r ^ 2 = u * (u * v) ^ (p448 / 2) := by
    rw [hr, show p448 / 2 = 2 * ((p448 - 3) / 4) + 1 by decide +kernel]; generalize (p448 - 3) / 4 = e; ring
  have sq : IsSquare (u * v) ↔ IsSquare (u / v) :=
    ⟨fun ⟨w, e⟩ => ⟨w / v, by field_simp; linear_combination e⟩,
     fun ⟨w, e⟩ => ⟨w * v, by field_simp at e; linear_combination v * e⟩⟩
  have euler := GF.pow_half (u * v) (by simp [hu, hv])
  rw [sq] at euler
  have e : SQRT_RATIO_M1 u v = (CT_EQ (v * r ^ 2) u, CT_ABS r) := by simp only [SQRT_RATIO_M1, Id.run_pure, ← hr]
  rw [e]
  refine ⟨(CT_ABS_spec r).1, fun _ _ h => ?_, (absurd · hu), (absurd · hv), fun _ _ h => ?_⟩ <;>
    simp only [(CT_ABS_spec r).2, CT_EQ]
  · rw [(euler.resolve_right (·.1 h)).2, mul_one] at check
    exact ⟨decide_eq_true check, by field_simp; linear_combination check⟩
  · rw [(euler.resolve_left (h ·.1)).2] at check
    exact ⟨decide_eq_false fun e => mul_ne_zero this hu (by linear_combination check - e),
      by field_simp; linear_combination check⟩

/-- Two representations are equal if and only if the points differ by a point of order dividing two. -/
theorem Equals_iff {r s : Element} {P Q : edwards448.Point} (hr : Represents r P) (hs : Represents s Q) :
    Equals r s ↔ 2 • P = 2 • Q := by
  obtain ⟨hg, -⟩ := den_ne P.2 (-Q).2
  rw [← sub_eq_zero (a := 2 • P), ← nsmul_sub, Point.two_nsmul_eq_zero, Point.val_sub]
  obtain ⟨x, y, z, t⟩ := r; obtain ⟨x', y', z', t'⟩ := s
  obtain ⟨hz, ex, ey, -⟩ := hr; obtain ⟨hz', ex', ey', -⟩ := hs
  simp only at hz ex ey hz' ex' ey'; subst ex ey ex' ey'
  simp only [Equals, CT_EQ, decide_eq_true_eq, Edwards.add, div_eq_zero_iff, Edwards.neg] at *
  rw [or_iff_left (by assumption), ← mul_eq_zero_iff_right (mul_ne_zero hz hz')]
  constructor <;> intro e <;> linear_combination e

/-- `s` encodes the points `±(x, y)`. Here `ρ` is the root of `(1 - y²) / (1 - d)` whose product with
`SQRT_MINUS_D` is nonnegative. -/
private structure Encodes (s : F) (Q : edwards448.Point) (ρ : F) : Prop where
  sign : IS_NEGATIVE s = false
  sign' : IS_NEGATIVE (ρ * SQRT_MINUS_D) = false
  sq : ρ ^ 2 * ((1 + s ^ 2) ^ 2 - 4 * D * s ^ 2) = 4 * s ^ 2
  x : (Q.1.1 * (1 + s ^ 2)) ^ 2 = 4 * s ^ 2
  y : Q.1.2 ^ 2 * ((1 + s ^ 2) ^ 2 - 4 * D * s ^ 2) = (1 - s ^ 2) ^ 2
  xy : Q.1.1 * Q.1.2 * (1 + s ^ 2) = ρ * (1 - s ^ 2)

private theorem Decode_eq_some {b : Bytes} {s : F} (hb : (s.bytesLE 56).toList = b) (hs : IS_NEGATIVE s = false)
    (h : IsSquare ((1 + s ^ 2) ^ 2 - 4 * D * s ^ 2)) : ∃ Q ρ, Decode b = some (.ofAffine Q.1) ∧ Encodes s Q ρ := by
  obtain ⟨hb, hb'⟩ := GF.bytesLE_eq_iff.1 hb
  obtain ⟨w, hw⟩ := h
  obtain ⟨-, -, -, -, k, k', -⟩ := constants
  have n := one_add_sq s
  have w0 : w ≠ 0 := by rintro rfl; exact quartic s (by simpa using hw)
  have spec := SQRT_RATIO_M1_spec 1 (((1 + s ^ 2) ^ 2 - 4 * D * s ^ 2) * (1 + s ^ 2) ^ 2)
  simp only [Decode, hb, GF.ofNat?_eq_some.2 hb', hs, ne_eq, not_true, ite_false, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true]
  generalize SQRT_RATIO_M1 1 (((1 + s ^ 2) ^ 2 - 4 * D * s ^ 2) * (1 + s ^ 2) ^ 2) = R at *
  obtain ⟨b, I⟩ := R
  obtain ⟨rfl, hI⟩ := spec.inv (w := w * (1 + s ^ 2)) (mul_ne_zero w0 n) (by rw [hw]; ring)
  obtain ⟨hu, hu'⟩ := CT_ABS_spec (2 * s * I * (1 + s ^ 2) * SQRT_MINUS_D)
  simp only
  generalize CT_ABS (2 * s * I * (1 + s ^ 2) * SQRT_MINUS_D) = u at *
  have hρ : (u * INVSQRT_MINUS_D) ^ 2 * (w * w) = 4 * s ^ 2 := by clear * - hu' hI k'; grind
  have hx : (u * I * (w * w) * INVSQRT_MINUS_D * (1 + s ^ 2)) ^ 2 = 4 * s ^ 2 := by clear * - hρ hI; grind
  have hy : ((1 - s ^ 2) * I * (1 + s ^ 2)) ^ 2 * (w * w) = (1 - s ^ 2) ^ 2 := by clear * - hI; grind
  refine ⟨⟨(_, _), onCurve_iff.2 ?_⟩, u * INVSQRT_MINUS_D, rfl, hs, ?_, hw ▸ hρ, hw ▸ hx, hw ▸ hy, ?_⟩
  · rw [hw]
    generalize u * I * (w * w) * INVSQRT_MINUS_D = x, (1 - s ^ 2) * I * (1 + s ^ 2) = y at *
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 n) (mul_ne_zero w0 w0))
    clear * - hx hy hw; grind
  · rwa [mul_assoc, mul_comm INVSQRT_MINUS_D, k', mul_one]
  · simp only [hw]; clear * - hI; grind

private theorem Decode_some {b : Bytes} {r : Element} (h : Decode b = some r) :
    ∃ s Q ρ, (s.bytesLE 56).toList = b ∧ Encodes s Q ρ ∧ r = .ofAffine Q.1 := by
  have h' := h
  simp only [Decode, ne_eq, Option.pure_def, Option.bind_eq_bind, Option.failure_eq_none, Option.bind_none,
    Option.ite_none_left_eq_some, Option.bind_eq_some_iff, GF.ofNat?_eq_some, not_not, Bool.not_eq_true',
    Bool.not_eq_true, Bool.not_eq_false] at h'
  obtain ⟨hb, s, hb', hs, sq, -⟩ := h'
  have hb := GF.bytesLE_eq_iff (h := by decide +kernel) |>.2 ⟨hb, hb'⟩
  have n := one_add_sq s
  obtain ⟨Q, ρ, e, h'⟩ := Decode_eq_some hb hs (by
    have spec := SQRT_RATIO_M1_spec 1 (((1 + s ^ 2) ^ 2 - 4 * D * s ^ 2) * (1 + s ^ 2) ^ 2)
    generalize SQRT_RATIO_M1 1 (((1 + s ^ 2) ^ 2 - 4 * D * s ^ 2) * (1 + s ^ 2) ^ 2) = R at *
    obtain ⟨_, I⟩ := R
    obtain rfl := sq
    have e : I ^ 2 * (((1 + s ^ 2) ^ 2 - 4 * D * s ^ 2) * (1 + s ^ 2) ^ 2) = 1 := by
      simpa using spec.cases one_ne_zero
    have : I ≠ 0 := by rintro rfl; simp at e
    exact ⟨1 / (I * (1 + s ^ 2)), by field_simp; linear_combination e⟩)
  exact ⟨s, Q, ρ, hb, h', Option.some.inj (h.symm.trans e)⟩

private theorem Encodes.valid {s ρ : F} {Q : edwards448.Point} (h : Encodes s Q ρ) : Valid edwards448 (.ofAffine Q.1) := by
  obtain ⟨P, e⟩ := (isEven_iff' Q).1 ⟨(1 - D) * ρ, mul_left_cancel₀ (quartic s) (by
    linear_combination -(1 - D) * h.y - (1 - D) ^ 2 * h.sq)⟩
  exact ⟨P, e ▸ .ofAffine Q⟩

/-- The string determines the point up to the point of order two, and conversely. -/
private theorem Encodes.eq_iff {s s' ρ ρ' : F} {Q Q' : edwards448.Point} (h : Encodes s Q ρ) (h' : Encodes s' Q' ρ') :
    s = s' ↔ 2 • Q = 2 • Q' := by
  have two := two
  have k : SQRT_MINUS_D ≠ 0 := by decide +kernel
  have d : 1 - D ≠ 0 := by decide +kernel
  rw [← Equals_iff (.ofAffine Q) (.ofAffine Q')]
  obtain ⟨⟨x, y⟩, c⟩ := Q; obtain ⟨⟨x', y'⟩, c'⟩ := Q'
  obtain ⟨hs, hρ, sq, hx, hy, hxy⟩ := h; obtain ⟨hs', hρ', sq', hx', hy', hxy'⟩ := h'
  have n := one_add_sq s; have n' := one_add_sq s'; have q := quartic s; have q' := quartic s'
  have r (h : ρ ^ 2 = ρ' ^ 2) : ρ = ρ' := mul_right_cancel₀ k (eq_of_sq_eq hρ hρ' (by rw [mul_pow, mul_pow, h]))
  simp only at *
  refine Iff.trans ?_ (decide_eq_true_iff (p := x * y' = y * x')).symm
  constructor
  · rintro rfl
    obtain rfl := r (mul_right_cancel₀ q (sq.trans sq'.symm))
    have e₁ : x ^ 2 = x' ^ 2 := mul_right_cancel₀ (pow_ne_zero 2 n) (by linear_combination hx - hx')
    have e₂ : x * y = x' * y' := mul_right_cancel₀ n (hxy.trans hxy'.symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e₁ with rfl | rfl <;> clear * - e₂ <;> grind
  · intro e
    obtain ⟨-, hf⟩ := den_ne c c'
    rw [onCurve_iff] at c c'; rw [← constants.1] at hf
    have ey : y ^ 2 = y' ^ 2 := by
      have : (y ^ 2 - y' ^ 2) * (1 - D * x * x' * y * y') = 0 := by clear * - c c' e; grind
      clear * - this hf; grind
    have e₁ : ρ ^ 2 * (1 - D) = 1 - y ^ 2 := mul_right_cancel₀ q (by linear_combination (1 - D) * sq + hy)
    have e₂ : ρ' ^ 2 * (1 - D) = 1 - y' ^ 2 := mul_right_cancel₀ q' (by linear_combination (1 - D) * sq' + hy')
    have y0 : y' ≠ 0 := by
      rintro rfl
      exact GF.not_isSquare (x := 1 - D) (by decide +kernel) ⟨(1 - D) * ρ', by linear_combination -(1 - D) * e₂⟩
    obtain rfl := r (mul_right_cancel₀ d (by rw [e₁, e₂, ey]))
    have exy : x * y = x' * y' := mul_right_cancel₀ y0 (by linear_combination y * e + x' * ey)
    rcases eq_or_ne ρ 0 with rfl | ρ0
    · have z {s : F} (h : 0 ^ 2 * ((1 + s ^ 2) ^ 2 - 4 * D * s ^ 2) = 4 * s ^ 2) : s = 0 :=
        mul_left_cancel₀ two ((pow_eq_zero_iff two_ne_zero).1 (by linear_combination -h) |>.trans (mul_zero _).symm)
      rw [z sq, z sq']
    · exact eq_of_sq_eq hs hs' (mul_left_cancel₀ (mul_ne_zero two ρ0) (by
        linear_combination (1 + s' ^ 2) * hxy - (1 + s ^ 2) * hxy' - (1 + s ^ 2) * (1 + s' ^ 2) * exy))

private theorem Encode_eq {r : Element} {P : edwards448.Point} (hr : Represents r (2 • P)) :
    ∃ s ρ, Encode r = s.bytesLE 56 ∧ Encodes s (2 • P) ρ := by
  have two := two
  obtain ⟨-, -, d, -, k, k', -⟩ := constants
  obtain ⟨w, hw⟩ := (isEven_iff' _).2 ⟨P, rfl⟩
  generalize 2 • P = R at *
  obtain ⟨⟨x, y⟩, c⟩ := R
  obtain ⟨x0, y0, z, t0⟩ := r
  obtain ⟨hz, ex, ey, et⟩ := hr
  simp only at hz hw ex ey et; subst ex ey et
  have spec := SQRT_RATIO_M1_spec 1 ((x * z + x * y * z) * (x * z - x * y * z) * ONE_MINUS_D * (x * z) ^ 2)
  simp only [Encode]
  generalize SQRT_RATIO_M1 1 ((x * z + x * y * z) * (x * z - x * y * z) * ONE_MINUS_D * (x * z) ^ 2) = R at *
  obtain ⟨b, J⟩ := R
  have c' := onCurve_iff.1 c
  rcases eq_or_ne x 0 with rfl | hx
  · refine ⟨_, 0, rfl, ?_⟩
    simp only [zero_mul, mul_zero, abs_zero]
    exact ⟨by decide +kernel, by decide +kernel, by simp, by simp, by simpa using c', by simp⟩
  have y1 : 1 - y ^ 2 ≠ 0 := fun e => hx ((x_eq_zero c).2 (sq_eq_one_iff.1 (by linear_combination -e)))
  have d0 : 1 - D ≠ 0 := by decide +kernel
  have w0 : w ≠ 0 := by rintro rfl; simp [y1, d0] at hw
  rw [d] at spec ⊢
  obtain ⟨-, hJ⟩ := spec.inv (w := w * (x * z) ^ 2) (by simp [*]) (by linear_combination (x * z) ^ 4 * hw)
  obtain ⟨hu, hu'⟩ := CT_ABS_spec (J * ((x * z + x * y * z) * (x * z - x * y * z)) * SQRT_MINUS_D)
  simp only
  generalize CT_ABS (J * ((x * z + x * y * z) * (x * z - x * y * z)) * SQRT_MINUS_D) = u at *
  obtain ⟨ρ, rfl⟩ : ∃ ρ, u = ρ * SQRT_MINUS_D := ⟨INVSQRT_MINUS_D * u, by linear_combination -u * k'⟩
  rw [show INVSQRT_MINUS_D * (ρ * SQRT_MINUS_D) = ρ by linear_combination ρ * k']
  obtain ⟨hs, hs'⟩ := CT_ABS_spec ((1 - D) * J * (x * z) * (ρ * z - x * y * z))
  generalize CT_ABS ((1 - D) * J * (x * z) * (ρ * z - x * y * z)) = s at *
  have hJ : J ^ 2 * ((1 - D) * (1 - y ^ 2) * (x * z) ^ 4) = 1 := by linear_combination hJ + J ^ 2 * (x * z) ^ 4 * hw
  have k0 : SQRT_MINUS_D ^ 2 ≠ 0 := by decide +kernel
  have hρ : ρ ^ 2 * (1 - D) = 1 - y ^ 2 := mul_right_cancel₀ k0 (by
    linear_combination (1 - D) * hu' + (1 - y ^ 2) * SQRT_MINUS_D ^ 2 * hJ)
  have ρ0 : ρ ≠ 0 := by rintro rfl; simp [eq_comm (a := (0 : F)), y1] at hρ
  have hS : s ^ 2 * (x * ρ) ^ 2 = (ρ - x * y) ^ 2 := by
    apply mul_left_cancel₀ (mul_ne_zero d0 (pow_ne_zero 2 (mul_ne_zero hx hz)))
    clear * - hs' hJ hρ; grind
  have e₁ : ρ ^ 2 * (1 - x ^ 2) = (x * y) ^ 2 := mul_left_cancel₀ d0 (by clear * - hρ c'; grind)
  have e₂ : ρ ^ 2 * (1 - D * x ^ 2) = x ^ 2 := mul_left_cancel₀ d0 (by clear * - hρ c'; grind)
  -- With w = 1 / x - y / ρ, s² = w², 1 + s² = 2 w / x and 1 - s² = 2 w y / ρ.
  have u₁ : (1 + s ^ 2) * (x ^ 2 * ρ) = 2 * (ρ - x * y) := mul_left_cancel₀ ρ0 (by linear_combination hS - e₁)
  have u₂ : (1 - s ^ 2) * (x * ρ ^ 2) = 2 * y * (ρ - x * y) := mul_left_cancel₀ hx (by linear_combination -hS - e₁)
  have n := pow_ne_zero 2 (mul_ne_zero hx ρ0)
  have X : (x * (1 + s ^ 2)) ^ 2 = 4 * s ^ 2 := mul_right_cancel₀ n (by clear * - u₁ hS; grind)
  have S : ρ ^ 2 * ((1 + s ^ 2) ^ 2 - 4 * D * s ^ 2) = 4 * s ^ 2 :=
    mul_left_cancel₀ (pow_ne_zero 2 hx) (by linear_combination ρ ^ 2 * X + 4 * s ^ 2 * e₂)
  refine ⟨s, ρ, rfl, hs, hu, S, X, mul_left_cancel₀ (pow_ne_zero 2 ρ0) ?_, mul_right_cancel₀ (mul_ne_zero hx ρ0) ?_⟩
  · apply mul_right_cancel₀ n
    linear_combination y ^ 2 * (x * ρ) ^ 2 * S + 4 * y ^ 2 * hS - ((1 - s ^ 2) * (x * ρ ^ 2) + 2 * y * (ρ - x * y)) * u₂
  · linear_combination y * u₁ - u₂

/-- The argument of `SQRT_RATIO_M1` in `Encode` is a square. -/
theorem isSquare_Encode {r : Element} (h : Valid edwards448 r) :
    IsSquare ((r.x + r.t) * (r.x - r.t) * ONE_MINUS_D * r.x ^ 2) := by
  obtain ⟨P, h⟩ := h
  obtain ⟨w, hw⟩ := (isEven_iff' _).2 ⟨P, rfl⟩
  exact ⟨w * r.x ^ 2, by rw [h.t, constants.2.2.1, h.x]; linear_combination ((2 • P).1.1 * r.z) ^ 4 * hw⟩

/-- The argument is zero, and `was_square` is FALSE, for the identity and no other element. -/
theorem was_square_Encode {r : Element} (h : Valid edwards448 r) :
    let v := (r.x + r.t) * (r.x - r.t) * ONE_MINUS_D * r.x ^ 2
    (v = 0 ↔ Equals r identity) ∧ (SQRT_RATIO_M1 1 v).1 = !Equals r identity := by
  intro v
  have zero : v = 0 ↔ Equals r identity := by
    obtain ⟨P, h⟩ := h
    have := x_eq_zero (2 • P).2
    rw [Equals_iff (s := identity) h (.ofAffine 0), smul_zero, Point.two_nsmul_eq_zero]
    simp only [v, h.x, h.t]
    have := h.z
    have : ONE_MINUS_D ≠ 0 := by decide +kernel
    grind
  refine ⟨zero, ?_⟩
  by_cases e : v = 0
  · rw [zero.1 e, (SQRT_RATIO_M1_spec 1 v).infinite e one_ne_zero]; rfl
  · rw [Bool.eq_false_of_ne_true (mt zero.2 e)]
    exact ((SQRT_RATIO_M1_spec 1 v).square one_ne_zero e (by simpa using isSquare_Encode h)).1

/-- Decoding gives valid representations. -/
theorem valid_Decode {b : Bytes} {r : Element} (h : Decode b = some r) : Valid edwards448 r := by
  obtain ⟨s, Q, ρ, -, n, rfl⟩ := Decode_some h; exact n.valid

/-- Decoding and encoding again gives the same string. -/
theorem Encode_Decode {b : Bytes} {r : Element} (h : Decode b = some r) : (Encode r).toList = b := by
  obtain ⟨s, Q, ρ, rfl, n, rfl⟩ := Decode_some h
  obtain ⟨P, hP⟩ := n.valid
  obtain ⟨s', ρ', e, n'⟩ := Encode_eq hP
  rw [e, (n'.eq_iff n).2 ((Equals_iff hP (.ofAffine Q)).1 (by simp [Equals, CT_EQ, mul_comm]))]

/-- Decoding an encoding succeeds and gives an equal element. -/
theorem Decode_Encode {r : Element} (h : Valid edwards448 r) : ∃ r', Decode (Encode r) = some r' ∧ Equals r r' := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨s, ρ, e, n⟩ := Encode_eq hP
  obtain ⟨Q, ρ', e', n'⟩ := Decode_eq_some (b := Encode r) (by rw [e]) n.sign (by
    rcases eq_or_ne ρ 0 with rfl | h
    · exact ⟨1 - s ^ 2 * (1 - 2 * D), by have := n.sq; grind⟩
    · exact ⟨2 * s / ρ, by field_simp; linear_combination n.sq⟩)
  exact ⟨_, e', (Equals_iff hP (.ofAffine Q)).2 ((n.eq_iff n').1 rfl)⟩

/-- Comparing encodings is the same as `Equals`. -/
theorem Encode_eq_iff {r s : Element} (hr : Valid edwards448 r) (hs : Valid edwards448 s) :
    Encode r = Encode s ↔ Equals r s := by
  obtain ⟨P, hP⟩ := hr; obtain ⟨Q, hQ⟩ := hs
  obtain ⟨a, ρ, e₁, n₁⟩ := Encode_eq hP
  obtain ⟨b, ρ', e₂, n₂⟩ := Encode_eq hQ
  rw [Equals_iff hP hQ, ← n₁.eq_iff n₂, e₁, e₂]
  exact ⟨fun e => GF.ext (by rw [← GF.natOfBytesLE_bytesLE 56 a (by decide +kernel), e, GF.natOfBytesLE_bytesLE]), by rintro rfl; rfl⟩

theorem valid_MAP (b : Vector Byte 56) : Valid edwards448 (MAP b) := by
  have two := two
  obtain ⟨-, -, -, e, -⟩ := constants
  simp only [MAP]
  generalize GF.ofNat p448 _ = t
  generalize hr : -t ^ 2 = r
  have spec := SQRT_RATIO_M1_spec ONE_MINUS_TWO_D ((r + 1) * ((D * (r - 1) + 1) * (D * (r - 1) - r)))
  generalize SQRT_RATIO_M1 ONE_MINUS_TWO_D ((r + 1) * ((D * (r - 1) + 1) * (D * (r - 1) - r))) = R at *
  obtain ⟨w, v⟩ := R
  simp only
  generalize hv : CT_SELECT v w (t * v) = v'
  generalize hw : v' * (v' * (r + 1)) * (r - 1) * ONE_MINUS_TWO_D + CT_SELECT 1 w (-1) = w3
  obtain ⟨-, abs⟩ := CT_ABS_spec (v' * (r + 1))
  have q : w3 ^ 2 = (1 + (v' * (r + 1)) ^ 2) ^ 2 - 4 * D * (v' * (r + 1)) ^ 2 := by
    rcases spec.cases (by decide +kernel) with ⟨rfl, h⟩ | ⟨rfl, -, rfl⟩ | ⟨rfl, -, -, h⟩ <;>
      simp only [CT_SELECT, Bool.false_eq_true, ite_false, ite_true] at hv hw <;> rw [e] at * <;> subst hv hw
    · linear_combination 4 * v ^ 2 * (r + 1) * h
    · ring
    · linear_combination 4 * (t * v) ^ 2 * (r + 1) * (t ^ 2 * h + (1 - 2 * D) * hr)
  generalize v' * (r + 1) = s at *
  generalize CT_ABS s = a at *
  have w0 : w3 ≠ 0 := fun e => quartic s (by rw [← q, e]; simp)
  have n : s ^ 2 + 1 ≠ 0 := add_comm 1 (s ^ 2) ▸ one_add_sq s
  let Q : edwards448.Point := ⟨(2 * a / (s ^ 2 + 1), (s ^ 2 - 1) / w3), onCurve_iff.2 (by
    field_simp; clear * - q abs; grind)⟩
  obtain ⟨P, e⟩ := (isEven_iff' Q).1 ⟨2 * (1 - D) * s / w3, by simp only [Q]; field_simp; linear_combination (1 - D) * q⟩
  refine ⟨P, e ▸ ⟨by simp [*], ?_, ?_, ?_⟩⟩ <;> simp only [Q] <;> field_simp

theorem valid_operations {r s : Element} (hr : Valid edwards448 r) (hs : Valid edwards448 s) (k : GF l) :
    Valid edwards448 (add r s) ∧ Valid edwards448 (neg r) ∧ Valid edwards448 (sub r s) ∧
      Valid edwards448 (mul k r) := ⟨hr.add hs, hr.neg, hr.add hs.neg, hr.mul _⟩

theorem valid_Derive (b : Vector Byte 112) : Valid edwards448 (Derive b) := (valid_MAP _).add (valid_MAP _)

theorem valid_generator : Valid edwards448 identity ∧ Valid edwards448 generator :=
  ⟨⟨0, by rw [smul_zero]; exact .ofAffine 0⟩, ⟨_, (Represents.ofAffine edwards448.base).mul 2⟩⟩

/-- The operations act on the points that are represented. -/
theorem represents_operations {r s : Element} {P Q : edwards448.Point} (hr : Represents r P) (hs : Represents s Q)
    (k : GF l) : Represents (add r s) (P + Q) ∧ Represents (neg r) (-P) ∧ Represents (sub r s) (P - Q) ∧
      Represents (mul k r) (k.val • P) ∧ Represents identity (0 : edwards448.Point) :=
  ⟨hr.add hs, hr.neg, sub_eq_add_neg P Q ▸ hr.add hs.neg, hr.mul _, .ofAffine 0⟩

/-- The laws of section 3, up to `Equals`, which the operations respect. -/
theorem group_laws {r r' s s' : Element} (hr : Valid edwards448 r) (hr' : Valid edwards448 r') (hs : Valid edwards448 s)
    (hs' : Valid edwards448 s') (j k : GF l) :
    Equals (add r identity) r ∧ Equals (add r (neg r)) identity ∧ Equals (add r s) (add s r) ∧
      Equals (add (add r s) s') (add r (add s s')) ∧ Equals (Nat.repeat (add · r) k.val identity) (mul k r) ∧
      Equals (Nat.repeat (add · r) l identity) identity ∧ Equals (mul (j + k) r) (add (mul j r) (mul k r)) ∧
      (Equals r r' → Equals s s' → Equals (add r s) (add r' s') ∧ Equals (neg r) (neg r') ∧ Equals (mul k r) (mul k r')) := by
  obtain ⟨P, hP⟩ := hr; obtain ⟨P', hP'⟩ := hr'; obtain ⟨Q, hQ⟩ := hs; obtain ⟨Q', hQ'⟩ := hs'
  have zero : Represents identity (0 : edwards448.Point) := .ofAffine 0
  have sum (n : ℕ) : Represents (Nat.repeat (add · r) n identity) (n • 2 • P) := by
    induction n with
    | zero => exact zero_nsmul (2 • P) ▸ zero
    | succ n ih => exact succ_nsmul (2 • P) n ▸ ih.add hP
  have order : l • 2 • 2 • P = 0 := by
    rw [← mul_nsmul, ← mul_nsmul, ← card_nsmul_eq_zero' (x := P), order_edwards448.2]; rfl
  refine ⟨(Equals_iff (hP.add zero) hP).2 (by simp), (Equals_iff (hP.add hP.neg) zero).2 (by simp),
    (Equals_iff (hP.add hQ) (hQ.add hP)).2 (by rw [add_comm]),
    (Equals_iff ((hP.add hQ).add hQ') (hP.add (hQ.add hQ'))).2 (by rw [add_assoc]),
    (Equals_iff (sum _) (hP.mul _)).2 rfl, (Equals_iff (sum _) zero).2 (by rw [smul_comm, order, smul_zero]),
    (Equals_iff (hP.mul _) ((hP.mul _).add (hP.mul _))).2 ?_, fun e e' => ?_⟩
  · rw [← add_nsmul, smul_comm _ (j + k).val, smul_comm _ (j.val + k.val), GF.val_add, ← nsmul_eq_mod_nsmul _ order]
  · rw [Equals_iff hP hP'] at e; rw [Equals_iff hQ hQ'] at e'
    exact ⟨(Equals_iff (hP.add hQ) (hP'.add hQ')).2 (by rw [nsmul_add, nsmul_add, e, e']),
      (Equals_iff hP.neg hP'.neg).2 (by rw [neg_nsmul, neg_nsmul, e]),
      (Equals_iff (hP.mul _) (hP'.mul _)).2 (by rw [smul_comm, e, smul_comm])⟩

theorem represents_multiMul {terms : List (GF l × Element)} {points : List edwards448.Point}
    (h : List.Forall₂ (fun t P => Represents t.2 P) terms points) :
    Represents (multiMul terms) (List.zipWith (fun t P => t.1.val • P) terms points).sum := by
  induction h with
  | nil => exact .ofAffine 0
  | cons h _ ih => exact (h.mul _).add ih

/-- The group has the prime order `l`: each element is one multiple of the generator. -/
theorem exists_unique_mul_generator {r : Element} (h : Valid edwards448 r) :
    l.Prime ∧ ∃! k : GF l, Equals r (mul k generator) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨primes448.2.1, ?_⟩
  have e (k : GF l) : Equals r (mul k generator) ↔ _ :=
    Equals_iff hP (((Represents.ofAffine edwards448.base).mul 2).mul k.val)
  simp only [smul_comm 2 (GF.val _), ← mul_nsmul' _ 2 2] at e
  simpa only [e] using exists_unique_multiple (l := l) (c := 2 * 2) (g := 2 * 2)
    (order_four (E := edwards448) (r := 1) (by decide +kernel)) order_edwards448.1
    (by decide +kernel) (by decide +kernel) order_edwards448.2 P

/-- The encoding of the generator is a root of 1/5. -/
theorem Encode_generator : GF.ofNat p448 (natOfBytesLE (Encode generator)) ^ 2 * curve448.P.1 = 1 := by decide +kernel

theorem decodeScalar_eq_some {b : Vector Byte 56} {s : GF l} : decodeScalar b = some s ↔ encodeScalar s = b := by
  simp [decodeScalar, encodeScalar, GF.ofNat?_eq_some, ← Vector.toList_inj, GF.bytesLE_eq_iff]

end Standards.Rfc9496.decaf448
