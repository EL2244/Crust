import Theorems.Rfc7748.Functions
import Theorems.Rfc9496.Common

/-! Section 4. -/
namespace Standards.Rfc9496.ristretto255
open Rfc7748 Edwards

theorem constants : D = edwards25519.d ∧ SQRT_M1 ^ 2 = -1 ∧ SQRT_AD_MINUS_ONE ^ 2 = -1 * D - 1 ∧
    INVSQRT_A_MINUS_D ^ 2 * (-1 - D) = 1 ∧ ONE_MINUS_D_SQ = 1 - D ^ 2 ∧ D_MINUS_ONE_SQ = (D - 1) ^ 2 ∧
    l = edwards25519.order ∧ 8 ∣ p25519 - 5 := by decide +kernel

private theorem Equals_ofAffine {x y x' y' : F} :
    Equals (.ofAffine (x, y)) (.ofAffine (x', y')) ↔ x * y' = y * x' ∨ y * y' = x * x' := by
  simp only [Equals, Extended.ofAffine, CT_EQ, Bool.or_eq_true]
  exact or_congr decide_eq_true_iff decide_eq_true_iff
private theorem two : (2 : F) ≠ 0 := GF.two_ne_zero'
private theorem onCurve_iff {x y : F} : edwards25519.OnCurve (x, y) ↔ -1 * x ^ 2 + y ^ 2 = 1 + D * x ^ 2 * y ^ 2 := Iff.rfl
private theorem not_sq' {s t : F} (hs : s ≠ 0) : D * s ^ 2 ≠ t ^ 2 := not_sq (E := edwards25519) hs

theorem SQRT_RATIO_M1_spec (u v : F) : IsSqrtRatio SQRT_M1 u v (SQRT_RATIO_M1 u v) := by
  have i := constants.2.1
  have := two
  have z : CT_ABS (0 : F) = 0 := by decide +kernel
  by_cases hu : u = 0
  · have : SQRT_RATIO_M1 u v = (true, 0) := by simp [SQRT_RATIO_M1, hu, CT_EQ, CT_SELECT, z]
    rw [this]; constructor <;> simp [hu]; decide +kernel
  by_cases hv : v = 0
  · have : SQRT_RATIO_M1 u v = (false, 0) := by simp [SQRT_RATIO_M1, hv, CT_EQ, CT_SELECT, z, hu, Ne.symm hu]
    rw [this]; constructor <;> simp [hu, hv]; decide +kernel
  obtain ⟨r, hr⟩ : ∃ r, r = u * v ^ 3 * (u * v ^ 7) ^ ((p25519 - 5) / 8) := ⟨_, rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = (u * v ^ 7) ^ (2 * ((p25519 - 5) / 8) + 1) := ⟨_, rfl⟩
  have check : v * r ^ 2 = u * χ := by rw [hr, hχ]; generalize (p25519 - 5) / 8 = e; ring
  have sq : IsSquare (u * v ^ 7) ↔ IsSquare (u / v) :=
    ⟨fun ⟨w, e⟩ => ⟨w / v ^ 4, by field_simp; linear_combination e⟩,
     fun ⟨w, e⟩ => ⟨w * v ^ 4, by field_simp at e; linear_combination v ^ 7 * e⟩⟩
  have euler := GF.pow_half (u * v ^ 7) (by simp [hu, hv])
  rw [show p25519 / 2 = (2 * ((p25519 - 5) / 8) + 1) * 2 by decide +kernel, pow_mul, ← hχ, sq] at euler
  have key : ∃ b s, SQRT_RATIO_M1 u v = (b, CT_ABS s) ∧
      (χ ^ 2 = 1 → b = true ∧ v * s ^ 2 = u) ∧ (χ ^ 2 = -1 → b = false ∧ v * s ^ 2 = SQRT_M1 * u) := by
    refine ⟨_, _, by simp only [SQRT_RATIO_M1, Id.run_pure, ← hr, check]; rfl, ?_⟩
    simp only [CT_EQ, CT_SELECT]
    generalize SQRT_M1 = j at *
    have e₁ : u * χ = u ↔ χ = 1 := by grind
    have e₂ : u * χ = -u ↔ χ = -1 := by grind
    have e₃ : u * χ = -u * j ↔ χ = -j := by grind
    simp only [e₁, e₂, e₃]
    clear hr hχ euler sq e₁ e₂ e₃
    constructor <;> intro h
    · rcases sq_eq_one_iff.1 h with rfl | rfl <;> grind
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans i.symm) with rfl | rfl <;> grind
  obtain ⟨b, s, e, h₁, h₂⟩ := key
  rw [e]
  refine ⟨(CT_ABS_spec s).1, fun _ _ h => ?_, (absurd · hu), (absurd · hv), fun _ _ h => ?_⟩ <;>
    simp only [(CT_ABS_spec s).2]
  · obtain ⟨rfl, e'⟩ := h₁ (by tauto); exact ⟨rfl, by field_simp; linear_combination e'⟩
  · obtain ⟨rfl, e'⟩ := h₂ (by tauto); exact ⟨rfl, by field_simp; linear_combination e'⟩

/-- Two representations are equal if and only if the points differ by a point of order dividing four. -/
theorem Equals_iff {r s : Element} {P Q : edwards25519.Point} (hr : Represents r P) (hs : Represents s Q) :
    Equals r s ↔ 4 • P = 4 • Q := by
  obtain ⟨hg, hf⟩ := den_ne P.2 (-Q).2
  rw [← sub_eq_zero (a := 4 • P), ← nsmul_sub, Point.four_nsmul_eq_zero, Point.val_sub, mul_eq_zero]
  obtain ⟨x, y, z, t⟩ := r; obtain ⟨x', y', z', t'⟩ := s
  obtain ⟨hz, ex, ey, -⟩ := hr; obtain ⟨hz', ex', ey', -⟩ := hs
  simp only at hz ex ey hz' ex' ey'; subst ex ey ex' ey'
  simp only [Equals, CT_EQ, Bool.or_eq_true, decide_eq_true_eq, Edwards.add, div_eq_zero_iff, Edwards.neg,
    show edwards25519.a = -1 from rfl] at *
  refine or_congr ?_ ?_ <;> rw [or_iff_left (by assumption), ← mul_eq_zero_iff_right (mul_ne_zero hz hz')] <;>
    constructor <;> intro e <;> linear_combination e

/-- `Q` is the point that the field element `s` decodes to. -/
private structure Normal (s : F) (Q : edwards25519.Point) : Prop where
  sign : IS_NEGATIVE s = false
  x : IS_NEGATIVE Q.1.1 = false
  t : IS_NEGATIVE (Q.1.1 * Q.1.2) = false
  y : Q.1.2 ≠ 0
  e : Q.1.2 * (1 + s ^ 2) = 1 - s ^ 2

private theorem Normal.unique {s s' : F} {Q Q' : edwards25519.Point} (h : Normal s Q) (h' : Normal s' Q') (e : 4 • Q = 4 • Q') :
    s = s' := by
  have := two
  replace e := Equals_ofAffine.1 ((Equals_iff (.ofAffine Q) (.ofAffine Q')).2 e)
  obtain ⟨⟨x, y⟩, c⟩ := Q; obtain ⟨⟨x', y'⟩, c'⟩ := Q'
  obtain ⟨hs, hx, ht, hy, he⟩ := h; obtain ⟨hs', hx', ht', hy', he'⟩ := h'
  simp only at *
  obtain ⟨hg, hf⟩ := den_ne c c'
  rw [onCurve_iff] at c c'; rw [← constants.1] at hg hf
  have n : 1 + y ≠ 0 := by grind
  have n' : 1 + y' ≠ 0 := by grind
  obtain rfl : y = y' := by
    rcases e with e | e
    · have : (y ^ 2 - y' ^ 2) * (1 - D * x * x' * y * y') = 0 := by clear * - c c' e; grind
      have : x ^ 2 = x' ^ 2 := by clear * - this hf e hy'; grind
      obtain rfl := eq_of_sq_eq hx hx' this
      clear * - e c c' n n'; grind
    · have : (x * y + x' * y') * (1 + D * x * x' * y * y') = 0 := by clear * - c c' e; grind
      have e' : x * y = -(x' * y') := by clear * - this hg; grind
      have := eq_of_sq_eq ht ht' (by rw [e', neg_sq])
      have e'' := this; have := two
      clear * - e e' e'' hy hy' this; grind
  exact eq_of_sq_eq hs hs' (mul_right_cancel₀ n (by linear_combination he - he'))

private theorem Normal.valid {s : F} {Q : edwards25519.Point} (h : Normal s Q) : Valid edwards25519 (.ofAffine Q.1) := by
  have := two
  have n : 1 + s ^ 2 ≠ 0 := fun e => by have := h.e; grind
  obtain ⟨P, e⟩ := (isEven_iff (R := edwards25519.eight) (GF.not_isSquare (by decide +kernel)) Q).1
    ⟨SQRT_AD_MINUS_ONE * (2 * s / (1 + s ^ 2)), by
      rw [eq_div_of_mul_eq n h.e, show edwards25519.a - edwards25519.d = SQRT_AD_MINUS_ONE ^ 2 by decide +kernel]; field_simp; ring⟩
  exact ⟨P, e ▸ .ofAffine Q⟩

private theorem Decode_eq_some {b : Bytes} {r : Element} : Decode b = some r ↔
    ∃ s Q, (s.bytesLE 32).toList = b ∧ Normal s Q ∧ r = .ofAffine Q.1 := by
  have := two
  simp only [GF.bytesLE_eq_iff, ← GF.ofNat?_eq_some, Decode]
  by_cases hb : b.length = 32
  swap; · simp [hb]
  rcases GF.ofNat? p25519 (natOfBytesLE b) with _ | s
  · simp [hb]
  rcases hs : IS_NEGATIVE s with _ | _
  swap; · simp [hb, hs]; exact fun _ _ _ h => by simp [h.sign] at hs
  have spec := SQRT_RATIO_M1_spec 1 ((-(D * (1 - s ^ 2) ^ 2) - (1 + s ^ 2) ^ 2) * (1 + s ^ 2) ^ 2)
  simp only [hb, hs, ne_eq, not_true, ite_false, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
    Bool.false_eq_true, true_and, Option.some.injEq, Option.failure_eq_none, Option.bind_none, exists_and_left,
    exists_eq_left', Option.ite_none_left_eq_some, Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_true,
    Bool.not_eq_false, decide_eq_false_iff_not]
  generalize hv : -(D * (1 - s ^ 2) ^ 2) - (1 + s ^ 2) ^ 2 = v at *
  generalize SQRT_RATIO_M1 1 (v * (1 + s ^ 2) ^ 2) = R at *
  obtain ⟨w, I⟩ := R
  simp only
  constructor
  · rintro ⟨⟨⟨rfl, ht⟩, hy⟩, rfl⟩
    obtain ⟨hx, hx'⟩ := CT_ABS_spec (2 * s * (I * (1 + s ^ 2)))
    have hI : I ^ 2 * (v * (1 + s ^ 2) ^ 2) = 1 := by simpa using spec.cases one_ne_zero
    generalize CT_ABS (2 * s * (I * (1 + s ^ 2))) = x at *
    generalize hy' : (1 - s ^ 2) * (I * (I * (1 + s ^ 2)) * v) = y at *
    have e : y * (1 + s ^ 2) = 1 - s ^ 2 := by linear_combination -(1 + s ^ 2) * hy' + (1 - s ^ 2) * hI
    have e' : x ^ 2 * v = 4 * s ^ 2 := by linear_combination v * hx' + 4 * s ^ 2 * hI
    have n : (1 + s ^ 2) ^ 2 ≠ 0 := fun e => by simp [e] at hI
    refine ⟨⟨(x, y), onCurve_iff.2 (mul_left_cancel₀ n ?_)⟩, ⟨hs, hx, ht, hy, e⟩, rfl⟩
    clear * - e e' hv; grind
  · rintro ⟨⟨⟨x, y⟩, c⟩, ⟨-, hx, ht, hy, e⟩, rfl⟩
    simp only at hx ht hy e
    have n : 1 + s ^ 2 ≠ 0 := fun e => by grind
    have c' := onCurve_iff.1 c
    have e' : x ^ 2 * v = 4 * s ^ 2 := by grind
    obtain ⟨t, t0, ht'⟩ : ∃ t, t ≠ 0 ∧ v = t ^ 2 := by
      rcases eq_or_ne x 0 with rfl | h
      · exact ⟨SQRT_AD_MINUS_ONE, by decide +kernel, by
          obtain rfl : s = 0 := mul_left_cancel₀ this (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination -e') |>.trans
            (mul_zero _).symm)
          linear_combination -hv - constants.2.2.1⟩
      · refine ⟨2 * s / x, fun e₀ => h ((x_eq_zero c).2 (.inl ?_)), by field_simp; linear_combination e'⟩
        obtain rfl : s = 0 := by simpa [h, this] using e₀
        simpa using e
    obtain ⟨rfl, hI⟩ := spec.inv (w := t * (1 + s ^ 2)) (mul_ne_zero t0 n) (by rw [ht']; ring)
    have ex : CT_ABS (2 * s * (I * (1 + s ^ 2))) = x :=
      CT_ABS_eq_iff.2 ⟨hx, mul_left_cancel₀ (pow_ne_zero 2 t0) (by grind)⟩
    have ey : (1 - s ^ 2) * (I * (I * (1 + s ^ 2)) * v) = y := mul_left_cancel₀ n (by grind)
    rw [ex, ey]
    exact ⟨⟨⟨rfl, ht⟩, hy⟩, rfl⟩

private theorem normal_zero : Normal 0 0 := by constructor <;> decide +kernel

private theorem Encode_eq {r : Element} {P : edwards25519.Point} (hr : Represents r (2 • P)) :
    ∃ s Q, Encode r = s.bytesLE 32 ∧ Normal s Q ∧ 4 • 2 • P = 4 • Q := by
  have := two
  have i := constants.2.1
  obtain ⟨w, hw⟩ := isEven_two_nsmul P
  generalize 2 • P = R at *
  have four := R.four_nsmul_eq_zero
  obtain ⟨⟨x, y⟩, c⟩ := R
  obtain ⟨x0, y0, z, t0⟩ := r
  obtain ⟨hz, ex, ey, et⟩ := hr
  simp only at hz hw four ex ey et; subst ex ey et
  have spec := SQRT_RATIO_M1_spec 1 ((z + y * z) * (z - y * z) * (x * z * (y * z)) ^ 2)
  simp only [Encode, Id.run_pure]
  generalize SQRT_RATIO_M1 1 ((z + y * z) * (z - y * z) * (x * z * (y * z)) ^ 2) = R at *
  obtain ⟨b, J⟩ := R
  simp only
  rcases eq_or_ne (x * y) 0 with h | h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (spec.infinite (by grind) one_ne_zero)
    refine ⟨_, 0, rfl, ?_, by rw [four.2 h, smul_zero]⟩
    simpa [CT_SELECT, show CT_ABS (0 : F) = 0 by decide +kernel] using normal_zero
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.1 h
  have c' := onCurve_iff.1 c
  have k := constants.2.2.2.1
  rw [show edwards25519.a - edwards25519.d = -1 - D from rfl] at hw
  have y1 : 1 - y ^ 2 ≠ 0 := fun e => hx ((x_eq_zero c).2 (sq_eq_one_iff.1 (by linear_combination -e)))
  have w0 : INVSQRT_A_MINUS_D * w ≠ 0 := fun e => y1 (by grind)
  obtain ⟨-, hJ⟩ := spec.inv (w := INVSQRT_A_MINUS_D * w * z ^ 3 * (x * y)) (by simp only [ne_eq, mul_eq_zero] at *; simp [*])
    (by grind)
  have hJ : J ^ 2 * (z ^ 6 * (1 - y ^ 2) * (x * y) ^ 2) = 1 := by clear * - hJ hw k; grind
  have zinv : J * ((z + y * z) * (z - y * z)) * (J * (x * z * (y * z))) * (x * y * z) = z⁻¹ := by
    field_simp; linear_combination hJ
  -- The point with the signs fixed, from either of the two rotations.
  have key (X Y den : F) (C : edwards25519.OnCurve (X, Y)) (hY : Y ≠ 0) (hX : X ≠ 0) (sign : IS_NEGATIVE (X * Y) = false)
      (hden : den ^ 2 * (z ^ 2 * (1 - Y ^ 2)) = 1) (e : x * Y = y * X ∨ y * Y = x * X) :
      ∃ Q, Normal (CT_ABS (den * (z - CT_SELECT (-(Y * z)) (IS_NEGATIVE X) (Y * z)))) Q ∧
        4 • (⟨(x, y), c⟩ : edwards25519.Point) = 4 • Q := by
    obtain ⟨hs, hs'⟩ := CT_ABS_spec (den * (z - CT_SELECT (-(Y * z)) (IS_NEGATIVE X) (Y * z)))
    generalize CT_ABS (den * _) = s at *
    have n : 1 - Y ^ 2 ≠ 0 := fun e => by simp [e] at hden
    rcases hn : IS_NEGATIVE X with _ | _ <;> simp only [hn, CT_SELECT, ite_true, ite_false, Bool.false_eq_true] at hs'
    · refine ⟨⟨(X, Y), C⟩, ⟨hs, hn, sign, hY, mul_left_cancel₀ n (by grind)⟩, (Equals_iff (.ofAffine _) (.ofAffine _)).1 ?_⟩
      simpa [Equals_ofAffine] using e
    · refine ⟨⟨(-X, -Y), by simpa [OnCurve] using C⟩, ⟨hs, by simp [IS_NEGATIVE_neg hX, hn], by simpa using sign,
        by simpa using hY, mul_left_cancel₀ n (by grind)⟩, (Equals_iff (.ofAffine _) (.ofAffine _)).1 ?_⟩
      simpa [Equals_ofAffine] using e
  have i0 : SQRT_M1 ≠ 0 := by decide +kernel
  simp only [zinv, mul_inv_cancel_right₀ hz]
  rcases rot : IS_NEGATIVE (x * y) with _ | _
  · obtain ⟨Q, h₁, h₂⟩ := key x y (J * (x * z * (y * z))) c hy hx rot (by linear_combination hJ) (.inl (mul_comm ..))
    exact ⟨_, Q, rfl, by simpa [CT_SELECT, hz] using h₁, h₂⟩
  · obtain ⟨Q, h₁, h₂⟩ := key (y * SQRT_M1) (x * SQRT_M1) (J * ((z + y * z) * (z - y * z)) * INVSQRT_A_MINUS_D)
      (onCurve_iff.2 (by grind)) (mul_ne_zero hx i0) (mul_ne_zero hy i0)
      (by rw [show y * SQRT_M1 * (x * SQRT_M1) = -(x * y) by grind, IS_NEGATIVE_neg h, rot]; rfl)
      (by clear * - hJ k c' i; grind) (.inr (by ring))
    refine ⟨_, Q, rfl, ?_, h₂⟩
    simpa [CT_SELECT, hz, mul_right_comm _ z SQRT_M1] using h₁

/-- The argument of `SQRT_RATIO_M1` in `Encode` is a square. -/
theorem isSquare_Encode {r : Element} (h : Valid edwards25519 r) :
    IsSquare ((r.z + r.y) * (r.z - r.y) * (r.x * r.y) ^ 2) := by
  obtain ⟨P, h⟩ := h
  obtain ⟨w, hw⟩ := isEven_two_nsmul P
  have k := constants.2.2.2.1
  rw [show edwards25519.a - edwards25519.d = -1 - D from rfl] at hw
  exact ⟨INVSQRT_A_MINUS_D * w * r.z * (r.x * r.y), by rw [h.y]; generalize r.x * _ = t; grind⟩

/-- The argument is zero, and `was_square` is FALSE, for the identity and no other element. -/
theorem was_square_Encode {r : Element} (h : Valid edwards25519 r) :
    let v := (r.z + r.y) * (r.z - r.y) * (r.x * r.y) ^ 2
    (v = 0 ↔ Equals r identity) ∧ (SQRT_RATIO_M1 1 v).1 = !Equals r identity := by
  intro v
  have zero : v = 0 ↔ Equals r identity := by
    obtain ⟨P, h⟩ := h
    have := x_eq_zero (2 • P).2
    rw [Equals_iff (s := identity) h (.ofAffine 0), smul_zero, Point.four_nsmul_eq_zero]
    simp only [v, h.x, h.y]
    have := h.z
    grind
  refine ⟨zero, ?_⟩
  by_cases e : v = 0
  · rw [zero.1 e, (SQRT_RATIO_M1_spec 1 v).infinite e one_ne_zero]; rfl
  · rw [Bool.eq_false_of_ne_true (mt zero.2 e)]
    exact ((SQRT_RATIO_M1_spec 1 v).square one_ne_zero e (by simpa using isSquare_Encode h)).1

/-- Decoding gives valid representations. -/
theorem valid_Decode {b : Bytes} {r : Element} (h : Decode b = some r) : Valid edwards25519 r := by
  obtain ⟨s, Q, -, n, rfl⟩ := Decode_eq_some.1 h; exact n.valid

/-- Decoding and encoding again gives the same string. -/
theorem Encode_Decode {b : Bytes} {r : Element} (h : Decode b = some r) : (Encode r).toList = b := by
  obtain ⟨s, Q, rfl, n, rfl⟩ := Decode_eq_some.1 h
  obtain ⟨P, hP⟩ := n.valid
  obtain ⟨s', Q', e, h', e'⟩ := Encode_eq hP
  rw [e, h'.unique n (e'.symm.trans ((Equals_iff hP (.ofAffine Q)).1 (by simp [Equals, CT_EQ, mul_comm])))]

/-- Decoding an encoding succeeds and gives an equal element. -/
theorem Decode_Encode {r : Element} (h : Valid edwards25519 r) : ∃ r', Decode (Encode r) = some r' ∧ Equals r r' := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨s, Q, e, h, e'⟩ := Encode_eq hP
  exact ⟨_, Decode_eq_some.2 ⟨s, Q, by rw [e], h, rfl⟩, (Equals_iff hP (.ofAffine Q)).2 e'⟩

/-- Comparing encodings is the same as `Equals`. -/
theorem Encode_eq_iff {r s : Element} (hr : Valid edwards25519 r) (hs : Valid edwards25519 s) :
    Encode r = Encode s ↔ Equals r s := by
  obtain ⟨P, hP⟩ := hr; obtain ⟨Q, hQ⟩ := hs
  obtain ⟨a, P', e₁, n₁, h₁⟩ := Encode_eq hP
  obtain ⟨b, Q', e₂, n₂, h₂⟩ := Encode_eq hQ
  rw [Equals_iff hP hQ, h₁, h₂, e₁, e₂]
  refine ⟨fun e => ?_, fun e => by rw [n₁.unique n₂ e]⟩
  have := (Decode_eq_some.2 ⟨a, P', rfl, n₁, rfl⟩).symm.trans (Decode_eq_some.2 ⟨b, Q', by rw [e], n₂, rfl⟩)
  exact (Equals_iff (.ofAffine P') (.ofAffine Q')).1 (by rw [Option.some.inj this]; simp [Equals, CT_EQ, mul_comm])

theorem valid_MAP (b : Vector Byte 32) : Valid edwards25519 (MAP b) := by
  have := two
  obtain ⟨-, i, k, -, e₁, e₂, -⟩ := constants
  simp only [MAP]
  generalize GF.ofNat p25519 _ = t
  generalize hr : SQRT_M1 * t ^ 2 = r
  have spec := SQRT_RATIO_M1_spec ((r + 1) * ONE_MINUS_D_SQ) ((-1 - r * D) * (r + D))
  generalize SQRT_RATIO_M1 ((r + 1) * ONE_MINUS_D_SQ) ((-1 - r * D) * (r + D)) = R at *
  obtain ⟨w, s₀⟩ := R
  simp only
  generalize hv : (-1 - r * D) * (r + D) = v at *
  generalize hs : CT_SELECT s₀ w (-CT_ABS (s₀ * t)) = s
  generalize hN : CT_SELECT (-1) w r * (r - 1) * D_MINUS_ONE_SQ - v = N
  have ni : ¬IsSquare SQRT_M1 := GF.not_isSquare (by decide +kernel)
  have r1 : r + 1 ≠ 0 := fun e => ni ⟨t, by grind⟩
  have u0 : (r + 1) * ONE_MINUS_D_SQ ≠ 0 := mul_ne_zero r1 (by decide +kernel)
  have abs := (CT_ABS_spec (s₀ * t)).2
  -- The point (s, N / v) is on the Jacobi quartic, or v = 0 and the result is the identity.
  have main : N ≠ 0 ∧ 1 + s ^ 2 ≠ 0 ∧
      s ^ 2 * ((D + 1) * N ^ 2) = s ^ 2 * (v ^ 2 * ((1 + s ^ 2) ^ 2 + D * (1 - s ^ 2) ^ 2)) := by
    rcases eq_or_ne v 0 with v0 | v0
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (spec.infinite v0 u0)
      obtain rfl : 0 = s := by simpa [CT_SELECT, show CT_ABS (0 : F) = 0 by decide +kernel] using hs
      refine ⟨?_, by simp, by simp⟩
      have : (-1 - 0 * D) * (0 + D) ≠ 0 ∧ (-1 - 1 * D) * (1 + D) ≠ 0 ∧ D_MINUS_ONE_SQ ≠ 0 := by decide +kernel
      simp only [CT_SELECT, Bool.false_eq_true, ite_false] at hN
      clear * - this hN hv v0; grind
    have q : (D + 1) * N ^ 2 = v ^ 2 * ((1 + s ^ 2) ^ 2 + D * (1 - s ^ 2) ^ 2) := by
      rw [e₁] at spec; rw [e₁] at u0; rw [e₂] at hN
      rcases spec.cases u0 with ⟨rfl, h⟩ | ⟨_, h, _⟩ | ⟨rfl, _, _, h⟩ <;>
        simp only [CT_SELECT, Bool.false_eq_true, ite_false, ite_true] at hs hN
      · subst hs hN hv; clear * - h; grind
      · exact absurd h v0
      · have : s ^ 2 * v = r * ((r + 1) * (1 - D ^ 2)) := by grind
        subst hN hv; clear * - this; grind
    refine ⟨fun e => ?_, fun e => ?_, by rw [q]⟩
    · have q : (1 + s ^ 2) ^ 2 + D * (1 - s ^ 2) ^ 2 = 0 := by simpa [e, v0] using q
      exact not_sq' (s := 1 - s ^ 2) (t := SQRT_M1 * (1 + s ^ 2)) 
        (fun e => pow_ne_zero 2 this (by clear * - q e; grind)) (by clear * - q i; grind)
    · exact not_sq' (s := 2 * v) (t := SQRT_M1 * SQRT_AD_MINUS_ONE * N) (mul_ne_zero this v0) (by clear * - q i k e; grind)
  obtain ⟨N0, w3, q⟩ := main
  have k0 : SQRT_AD_MINUS_ONE ≠ 0 := by decide +kernel
  let Q : edwards25519.Point := ⟨(2 * s * v / (N * SQRT_AD_MINUS_ONE), (1 - s ^ 2) / (1 + s ^ 2)), onCurve_iff.2 (by
    field_simp; clear * - q k; grind)⟩
  obtain ⟨P, e⟩ := (isEven_iff (R := edwards25519.eight) (GF.not_isSquare (by decide +kernel)) Q).1
    ⟨SQRT_AD_MINUS_ONE * (2 * s / (1 + s ^ 2)), by
      rw [show edwards25519.a - edwards25519.d = SQRT_AD_MINUS_ONE ^ 2 by decide +kernel]; simp only [Q]; field_simp; ring⟩
  refine ⟨P, e ▸ ⟨by simp [*], ?_, ?_, ?_⟩⟩ <;> simp only [Q] <;> field_simp

theorem valid_operations {r s : Element} (hr : Valid edwards25519 r) (hs : Valid edwards25519 s) (k : GF l) :
    Valid edwards25519 (add r s) ∧ Valid edwards25519 (neg r) ∧ Valid edwards25519 (sub r s) ∧
      Valid edwards25519 (mul k r) := ⟨hr.add hs, hr.neg, hr.add hs.neg, hr.mul _⟩

theorem valid_Derive (b : Vector Byte 64) : Valid edwards25519 (Derive b) := (valid_MAP _).add (valid_MAP _)

theorem valid_generator : Valid edwards25519 identity ∧ Valid edwards25519 generator :=
  ⟨⟨0, by rw [smul_zero]; exact .ofAffine 0⟩, ⟨((l + 1) / 2) • edwards25519.base, by
    rw [← mul_nsmul, (Point.nsmul_eq_iff _ _ edwards25519.base).2 (by decide +kernel)]
    exact .ofAffine edwards25519.base⟩⟩

/-- The operations act on the points that are represented. -/
theorem represents_operations {r s : Element} {P Q : edwards25519.Point} (hr : Represents r P) (hs : Represents s Q)
    (k : GF l) : Represents (add r s) (P + Q) ∧ Represents (neg r) (-P) ∧ Represents (sub r s) (P - Q) ∧
      Represents (mul k r) (k.val • P) ∧ Represents identity (0 : edwards25519.Point) :=
  ⟨hr.add hs, hr.neg, sub_eq_add_neg P Q ▸ hr.add hs.neg, hr.mul _, .ofAffine 0⟩

/-- The laws of section 3, up to `Equals`, which the operations respect. -/
theorem group_laws {r r' s s' : Element} (hr : Valid edwards25519 r) (hr' : Valid edwards25519 r') (hs : Valid edwards25519 s)
    (hs' : Valid edwards25519 s') (j k : GF l) :
    Equals (add r identity) r ∧ Equals (add r (neg r)) identity ∧ Equals (add r s) (add s r) ∧
      Equals (add (add r s) s') (add r (add s s')) ∧ Equals (Nat.repeat (add · r) k.val identity) (mul k r) ∧
      Equals (Nat.repeat (add · r) l identity) identity ∧ Equals (mul (j + k) r) (add (mul j r) (mul k r)) ∧
      (Equals r r' → Equals s s' → Equals (add r s) (add r' s') ∧ Equals (neg r) (neg r') ∧ Equals (mul k r) (mul k r')) := by
  obtain ⟨P, hP⟩ := hr; obtain ⟨P', hP'⟩ := hr'; obtain ⟨Q, hQ⟩ := hs; obtain ⟨Q', hQ'⟩ := hs'
  have zero : Represents identity (0 : edwards25519.Point) := .ofAffine 0
  have sum (n : ℕ) : Represents (Nat.repeat (add · r) n identity) (n • 2 • P) := by
    induction n with
    | zero => exact zero_nsmul (2 • P) ▸ zero
    | succ n ih => exact succ_nsmul (2 • P) n ▸ ih.add hP
  have order : l • 4 • 2 • P = 0 := by
    rw [← mul_nsmul, ← mul_nsmul, ← card_nsmul_eq_zero' (x := P), order_edwards25519.2]; rfl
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

theorem represents_multiMul {terms : List (GF l × Element)} {points : List edwards25519.Point}
    (h : List.Forall₂ (fun t P => Represents t.2 P) terms points) :
    Represents (multiMul terms) (List.zipWith (fun t P => t.1.val • P) terms points).sum := by
  induction h with
  | nil => exact .ofAffine 0
  | cons h _ ih => exact (h.mul _).add ih

/-- The group has the prime order `l`: each element is one multiple of the generator. -/
theorem exists_unique_mul_generator {r : Element} (h : Valid edwards25519 r) :
    l.Prime ∧ ∃! k : GF l, Equals r (mul k generator) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨primes25519.2.1, ?_⟩
  have e (k : GF l) : Equals r (mul k generator) ↔ _ :=
    Equals_iff hP ((Represents.ofAffine edwards25519.base).mul k.val)
  simp only [smul_comm 4 (GF.val _), ← mul_nsmul' _ 4 2] at e
  simpa only [e] using exists_unique_multiple (l := l) (c := 4 * 2) (g := 4) order_eight order_edwards25519.1
    (by decide +kernel) (by decide +kernel) order_edwards25519.2 P

/-- Masking the top bit is reduction modulo `2^255`. -/
theorem mask_eq (b : Vector Byte 32) : natOfBytesLE (b.set 31 (b[31] &&& 0x7f)) = natOfBytesLE b % 2 ^ 255 :=
  Rfc7748.mask_eq b

theorem decodeScalar_eq_some {b : Vector Byte 32} {s : GF l} : decodeScalar b = some s ↔ encodeScalar s = b := by
  simp [decodeScalar, encodeScalar, GF.ofNat?_eq_some, ← Vector.toList_inj, GF.bytesLE_eq_iff]

end Standards.Rfc9496.ristretto255
