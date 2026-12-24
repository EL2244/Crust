import Theorems.Curve.Chord

/-! Complete Edwards curves, and the birational map to Montgomery curves. -/
namespace Standards.Edwards
variable {F : Type} [Field F] [DecidableEq F] {E : Edwards F} {M : Montgomery F} {c x y x₁ y₁ x₂ y₂ : F}

class Complete (E : Edwards F) : Prop where
  two : (2 : F) ≠ 0
  a : IsSquare E.a
  a_ne : E.a ≠ 0
  d : ¬IsSquare E.d

/-- `E` and `M` correspond under `x = c u / v`, `y = (u - 1) / (u + 1)`. -/
structure Matches (E : Edwards F) (M : Montgomery F) (c : F) : Prop where
  a : c ^ 2 * E.a * M.B = M.A + 2
  d : c ^ 2 * E.d * M.B = M.A - 2

def toMontgomery (c : F) : F × F → Option (F × F)
  | (x, y) => if y = 1 then none else some ((1 + y) / (1 - y), c * ((1 + y) / (1 - y)) / x)

def ofMontgomery (c : F) : Option (F × F) → F × F
  | none => (0, 1)
  | some (u, v) => (c * u / v, (u - 1) / (u + 1))

section
omit [DecidableEq F]
variable [h : E.Complete]

theorem not_sq {s t : F} (hs : s ≠ 0) : E.d * s ^ 2 ≠ t ^ 2 := fun e =>
  h.d ⟨t / s, by field_simp; linear_combination e⟩

theorem d_ne : E.d ≠ 0 := fun e => h.d (by simp [e])

theorem a_sub_ne (y : F) : E.a - E.d * y ^ 2 ≠ 0 := by
  obtain ⟨r, hr⟩ := h.a
  rcases eq_or_ne y 0 with rfl | hy
  · simpa using h.a_ne
  · exact fun e => not_sq (E := E) (t := r) hy (by linear_combination hr - e)

theorem a_sub_d_ne : E.a - E.d ≠ 0 := by simpa using a_sub_ne (E := E) 1

theorem x_eq_zero (hP : E.OnCurve (x, y)) : x = 0 ↔ y = 1 ∨ y = -1 := by
  have := a_sub_ne (E := E) y
  have e : x ^ 2 * (E.a - E.d * y ^ 2) = 1 - y ^ 2 := by rw [OnCurve] at hP; linear_combination hP
  rw [← sq_eq_one_iff, ← pow_eq_zero_iff two_ne_zero, ← mul_eq_zero_iff_right this, e, sub_eq_zero, eq_comm]

/-- The denominators of the addition law do not vanish. -/
theorem den_ne (h₁ : E.OnCurve (x₁, y₁)) (h₂ : E.OnCurve (x₂, y₂)) :
    1 + E.d * x₁ * x₂ * y₁ * y₂ ≠ 0 ∧ 1 - E.d * x₁ * x₂ * y₁ * y₂ ≠ 0 := by
  obtain ⟨r, hr⟩ := h.a
  have := h.two
  have key (e : F) (he : e ^ 2 = 1) : E.d * x₁ * x₂ * y₁ * y₂ ≠ e := fun H => by
    rw [OnCurve, hr] at h₁ h₂
    have k (s : F) (hs : s ^ 2 = 1) : r * x₂ + s * y₂ = 0 := by
      by_contra n
      refine not_sq (E := E) (s := x₁ * y₁ * (r * x₂ + s * y₂)) (t := r * x₁ + s * e * y₁) (by grind) ?_
      linear_combination E.d * x₁ ^ 2 * y₁ ^ 2 * h₂ + (E.d * x₁ ^ 2 * y₁ ^ 2 * y₂ ^ 2 - y₁ ^ 2 * e ^ 2) * hs +
        (E.d * x₁ * x₂ * y₁ * y₂ + e + 2 * r * s * x₁ * y₁) * H - h₁ + (1 - y₁ ^ 2) * he
    have := k 1 (by ring); have := k (-1) (by ring)
    grind
  exact ⟨fun e => key (-1) (by ring) (by linear_combination e), fun e => key 1 (by ring) (by linear_combination -e)⟩

theorem onCurve_add (h₁ : E.OnCurve (x₁, y₁)) (h₂ : E.OnCurve (x₂, y₂)) : E.OnCurve (E.add (x₁, y₁) (x₂, y₂)) := by
  obtain ⟨_, _⟩ := den_ne h₁ h₂
  simp only [add, OnCurve] at *
  generalize hg : 1 + E.d * x₁ * x₂ * y₁ * y₂ = g at *
  generalize hf : 1 - E.d * x₁ * x₂ * y₁ * y₂ = f at *
  field_simp
  subst f g
  generalize E.a = a, E.d = d at *
  linear_combination (-a^2*d*x₁^2*x₂^4*y₂^2 - 2*a^2*x₂^4*y₂^2 + a^2*x₂^4 + a*d^2*x₁^2*x₂^4*y₂^4 -
    a*d*x₁^2*x₂^2*y₂^4 - a*d*x₂^4*y₁^2*y₂^2 + 2*a*d*x₂^4*y₂^4 - 2*a*x₂^2*y₂^4 + 4*a*x₂^2*y₂^2 +
    d^3*x₁^2*x₂^4*y₁^2*y₂^4 + d^2*x₂^4*y₁^2*y₂^4 - d^2*x₂^4*y₂^4 - d*x₂^2*y₁^2*y₂^4 - 2*d*x₂^2*y₂^2 + y₂^4) * h₁ +
    (a^2*d*x₁^4*x₂^2*y₂^2 + 2*a^2*x₁^2*x₂^2*y₂^2 - a^2*x₁^2*x₂^2 - 2*a*d*x₁^2*x₂^2*y₂^2 - a*x₁^2*y₂^2 +
    2*a*x₂^2*y₁^2*y₂^2 - a*x₂^2*y₁^2 - 2*a*x₂^2*y₂^2 + a*x₂^2 + d*x₂^2*y₁^4*y₂^2 - 2*d*x₂^2*y₁^2*y₂^2 +
    d*x₂^2*y₂^2 - y₁^2*y₂^2 + y₂^2 + 1) * h₂

omit h in
/-- The product of the `u` of two points and their sum is a square up to a constant. -/
theorem y_add (h₁ : E.OnCurve (x₁, y₁)) (h₂ : E.OnCurve (x₂, y₂)) (hd : 1 - E.d * x₁ * x₂ * y₁ * y₂ ≠ 0) :
    (1 + (E.add (x₁, y₁) (x₂, y₂)).2) * ((E.a - E.d) * (y₂ - y₁) ^ 2) =
      (1 - (E.add (x₁, y₁) (x₂, y₂)).2) * ((E.a - E.d * y₁ ^ 2) * (E.a - E.d * y₂ ^ 2) * (x₂ - x₁) ^ 2) := by
  simp only [add, OnCurve] at *
  generalize hf : 1 - E.d * x₁ * x₂ * y₁ * y₂ = f at *
  field_simp
  subst f
  generalize E.a = a, E.d = d at *
  linear_combination (a - d*y₂^2)*(-a*x₁*x₂ + 2*a*x₂^2 + d*x₁*x₂*y₁*y₂ - 2*d*x₂^2*y₁*y₂ + y₁*y₂ - 1) * h₁ +
    (-a^2*x₁*x₂ + a*d*x₁*x₂*y₁^2 + a*d*x₁*x₂*y₁*y₂ - 2*a*y₁^2 + a*y₁*y₂ + a - d^2*x₁*x₂*y₁^3*y₂ + d*y₁^3*y₂ +
    d*y₁^2 - 2*d*y₁*y₂) * h₂

/-- Two points and the negative of their sum are collinear on the Montgomery curve. -/
theorem collinear (h₁ : E.OnCurve (x₁, y₁)) (h₂ : E.OnCurve (x₂, y₂)) {x₃ y₃ : F}
    (e : E.add (x₁, y₁) (x₂, y₂) = (x₃, y₃)) :
    x₁ * x₂ * (y₂ - y₁) * (1 + y₃) = x₃ * (x₁ * (1 + y₂) * (y₁ - y₃) + x₂ * (1 + y₁) * (y₃ - y₂)) := by
  obtain ⟨_, _⟩ := den_ne h₁ h₂
  cases e
  simp only [OnCurve] at *
  generalize hg : 1 + E.d * x₁ * x₂ * y₁ * y₂ = g at *
  generalize hf : 1 - E.d * x₁ * x₂ * y₁ * y₂ = f at *
  field_simp
  subst f g
  generalize E.a = a, E.d = d at *
  linear_combination -x₂*y₂*(a*x₁*x₂^2 + d*x₁*x₂^2*y₁*y₂ - d*x₁*x₂^2*y₂^2 + x₁*y₂^2 + x₁*y₂ + x₂*y₁) * h₁ +
    x₁*(a*x₁^2*x₂*y₂ + x₁*y₁*y₂ + x₂*y₁^2*y₂ + x₂*y₁^2 + x₂*y₁ - x₂*y₂) * h₂

omit h in
theorem add_comm' (P Q : F × F) : E.add P Q = E.add Q P := by
  simp only [add]; congr 2 <;> ring

omit h in
theorem Matches.four (m : E.Matches M c) : c ^ 2 * (E.a - E.d) * M.B = 4 := by linear_combination m.a - m.d

theorem Matches.c_ne (m : E.Matches M c) : c ≠ 0 ∧ M.B ≠ 0 := by
  have : c ^ 2 * (E.a - E.d) * M.B ≠ 0 := by
    rw [m.four, show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h.two h.two
  simp_all

theorem Matches.eq (m : E.Matches M c) :
    M.A = 2 * (E.a + E.d) / (E.a - E.d) ∧ M.B = 2 ^ 2 / (c ^ 2 * (E.a - E.d)) := by
  have := a_sub_d_ne (E := E); have := m.c_ne.1
  constructor <;> field_simp
  · linear_combination E.d * m.four - (E.a - E.d) * m.d
  · linear_combination m.four

theorem Matches.smooth (m : E.Matches M c) : M.Smooth := by
  refine ⟨h.two, m.c_ne.2, fun e => ?_⟩
  have : (c ^ 2 * E.a * M.B) * (c ^ 2 * E.d * M.B) = 0 := by rw [m.a, m.d]; linear_combination e
  simp [m.c_ne, h.a_ne, d_ne] at this

end

variable [h : E.Complete]

theorem Matches.onCurve (m : E.Matches M c) {P : F × F} (hP : E.OnCurve P) : M.OnCurve (toMontgomery c P) := by
  obtain ⟨x, y⟩ := P
  simp only [toMontgomery]
  split_ifs with hy
  · trivial
  rcases eq_or_ne x 0 with rfl | hx
  · obtain rfl := ((x_eq_zero hP).1 rfl).resolve_left hy
    simp [Montgomery.OnCurve]
  · have := sub_ne_zero.2 (Ne.symm hy)
    have := h.two
    have ha := m.a; have hd := m.d
    simp only [OnCurve, Montgomery.OnCurve] at *
    field_simp
    grind

theorem Matches.left_inv (m : E.Matches M c) {P : F × F} (hP : E.OnCurve P) : ofMontgomery c (toMontgomery c P) = P := by
  obtain ⟨x, y⟩ := P
  have := m.c_ne.1; have := h.two
  simp only [toMontgomery]
  split_ifs with hy
  · rw [hy, (x_eq_zero hP).2 (.inl hy)]; rfl
  have := sub_ne_zero.2 (Ne.symm hy)
  rcases eq_or_ne x 0 with rfl | hx
  · obtain rfl := ((x_eq_zero hP).1 rfl).resolve_left hy
    simp [ofMontgomery]
  · have : 1 + y ≠ 0 := fun e => hx ((x_eq_zero hP).2 (.inr (by linear_combination e)))
    simp only [ofMontgomery]
    congr 1 <;> field_simp
    ring_nf; field_simp

theorem Matches.right_inv (m : E.Matches M c) {P : Option (F × F)} (hP : M.OnCurve P) :
    E.OnCurve (ofMontgomery c P) ∧ toMontgomery c (ofMontgomery c P) = P := by
  rcases P with _ | ⟨u, v⟩
  · simp [ofMontgomery, toMontgomery, OnCurve]
  obtain ⟨hc, hB⟩ := m.c_ne
  have h2 := h.two
  have ha := m.a; have hd := m.d
  obtain ⟨r, hr⟩ := h.a
  have hr0 : r ≠ 0 := fun e => h.a_ne (by simp [hr, e])
  rw [Montgomery.OnCurve] at hP
  have hu : u + 1 ≠ 0 := fun e => by
    have : M.B * (E.d * c ^ 2) = M.B * v ^ 2 := by grind
    exact not_sq hc (mul_left_cancel₀ hB this)
  have hy : (u - 1) / (u + 1) ≠ 1 := by rw [Ne, div_eq_one_iff_eq hu]; grind
  have e : (1 + (u - 1) / (u + 1)) / (1 - (u - 1) / (u + 1)) = u := by field_simp; ring_nf; field_simp
  simp only [ofMontgomery, toMontgomery, OnCurve, hy, e, ite_false]
  rcases eq_or_ne v 0 with rfl | hv
  · obtain rfl : u = 0 := by
      by_contra h0
      have : E.d * (u - 1) ^ 2 = (r * (u + 1)) ^ 2 := by
        apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h0 (pow_ne_zero 2 hc)) hB)
        rw [hr] at ha
        linear_combination u * (u - 1) ^ 2 * hd - u * (u + 1) ^ 2 * ha + 4 * hP
      exact not_sq (fun e => by simp [e, hr0, hu, eq_comm (a := (0 : F))] at this) this
    simp
  · have hu0 : u ≠ 0 := by rintro rfl; simp [hB, hv] at hP
    constructor
    · field_simp
      apply mul_left_cancel₀ hB
      linear_combination u ^ 2 * (u + 1) ^ 2 * ha - u ^ 2 * (u - 1) ^ 2 * hd - 4 * u * hP
    · congr 2; field_simp

omit [DecidableEq F] h in
private theorem chord_mul {A B u₁ v₁ u₂ v₂ l : F} (h₁ : B * v₁ ^ 2 = u₁ ^ 3 + A * u₁ ^ 2 + u₁)
    (h₂ : B * v₂ ^ 2 = u₂ ^ 3 + A * u₂ ^ 2 + u₂) (hu : u₂ - u₁ ≠ 0) (hl : l = (v₂ - v₁) / (u₂ - u₁)) :
    (B * l ^ 2 - A - u₁ - u₂) * (u₁ * u₂) * (u₂ - u₁) ^ 2 = B * (v₁ * u₂ - v₂ * u₁) ^ 2 := by
  subst hl; field_simp
  linear_combination u₂ * (u₁ - u₂) * h₁ + u₁ * (u₂ - u₁) * h₂

private theorem Matches.add_of_ne (m : E.Matches M c) (h₁ : E.OnCurve (x₁, y₁)) (h₂ : E.OnCurve (x₂, y₂))
    (hx₂ : x₂ ≠ 0) (hy₁ : y₁ ≠ 1) (hy : y₁ ≠ y₂) :
    toMontgomery c (E.add (x₁, y₁) (x₂, y₂)) = M.add (toMontgomery c (x₁, y₁)) (toMontgomery c (x₂, y₂)) := by
  have := m.smooth
  obtain ⟨hc, hB⟩ := m.c_ne
  have h2 := h.two
  have hy₂ : y₂ ≠ 1 := fun e => hx₂ ((x_eq_zero h₂).2 (.inl e))
  have hy₂' : 1 + y₂ ≠ 0 := fun e => hx₂ ((x_eq_zero h₂).2 (.inr (by linear_combination e)))
  have n₁ := sub_ne_zero.2 hy₁.symm; have n₂ := sub_ne_zero.2 hy₂.symm; have n := sub_ne_zero.2 hy.symm
  have had := a_sub_d_ne (E := E)
  have du : (1 + y₂) / (1 - y₂) - (1 + y₁) / (1 - y₁) = 2 * (y₂ - y₁) / ((1 - y₁) * (1 - y₂)) := by
    field_simp; ring
  have hu : (1 + y₂) / (1 - y₂) - (1 + y₁) / (1 - y₁) ≠ 0 := by rw [du]; simp [*]
  have hu' := (sub_ne_zero.1 hu).symm
  have c₁ := m.onCurve h₁; have c₂ := m.onCurve h₂
  have c₃ := (show M.Point from ⟨_, c₁⟩ + ⟨_, c₂⟩).2
  change M.OnCurve (M.add _ _) at c₃
  have s₂ : E.a - E.d * y₂ ^ 2 = (1 - y₂) * (1 + y₂) / x₂ ^ 2 := by
    rw [OnCurve] at h₂; field_simp; linear_combination h₂
  rcases eq_or_ne x₁ 0 with rfl | hx₁
  · obtain rfl := ((x_eq_zero h₁).1 rfl).resolve_left hy₁
    have : -y₂ ≠ 1 := fun e => hy₂' (by linear_combination -e)
    have hu₂ : 0 ≠ (1 + y₂) / (1 - y₂) := (div_ne_zero hy₂' n₂).symm
    have U : M.B * (c / x₂) ^ 2 - M.A - (1 + y₂) / (1 - y₂) = (1 - y₂) / (1 + y₂) := by
      rw [m.eq.1, m.eq.2]; rw [OnCurve] at h₂
      linear_combination (norm := (field_simp; ring))
        -4 / (x₂ ^ 2 * (E.a - E.d) * (1 - y₂) * (1 + y₂)) * h₂
    have l : c * ((1 + y₂) / (1 - y₂)) / x₂ / ((1 + y₂) / (1 - y₂)) = c / x₂ := by field_simp
    simp [toMontgomery, add, Montgomery.add, hy₁, hy₂, this, hu₂, l, U, ← sub_eq_add_neg]
    field_simp
  obtain ⟨hg, hf⟩ := den_ne h₁ h₂
  have Y := y_add h₁ h₂ hf
  have h₃ := onCurve_add h₁ h₂
  rcases hR : E.add (x₁, y₁) (x₂, y₂) with ⟨x₃, y₃⟩
  have X := collinear h₁ h₂ hR
  simp only [hR] at Y h₃
  have hy₃ : y₃ ≠ 1 := by
    rintro rfl; simp [had, n, one_add_one_eq_two, h2] at Y
  have n₃ := sub_ne_zero.2 hy₃.symm
  have hy₁' : 1 + y₁ ≠ 0 := fun e => hx₁ ((x_eq_zero h₁).2 (.inr (by linear_combination e)))
  have s₁ : E.a - E.d * y₁ ^ 2 = (1 - y₁) * (1 + y₁) / x₁ ^ 2 := by
    rw [OnCurve] at h₁; field_simp; linear_combination h₁
  simp only [toMontgomery, Montgomery.add, hy₁, hy₂, hy₃, hu', false_and, ite_false] at c₁ c₂ c₃ ⊢
  have U := eq_div_of_mul_eq (by simp [*]) ((mul_assoc ..).symm.trans (chord_mul c₁ c₂ hu rfl))
  have U' := (div_eq_div_iff n₃ (by simp [*])).2 (Y.trans (mul_comm ..))
  rw [show M.B * _ / _ = (1 + y₃) / (1 - y₃) by
    rw [U', du, m.eq.2, s₁, s₂]; field_simp] at U
  rw [U] at c₃ ⊢
  congr 2
  rcases eq_or_ne x₃ 0 with rfl | hx₃
  · obtain rfl := ((x_eq_zero h₃).1 rfl).resolve_left hy₃
    simpa [Montgomery.OnCurve, hB, eq_comm (a := (0 : F))] using c₃
  · rw [du]
    field_simp
    linear_combination 2 * (1 - y₁) * X

private theorem Matches.add_self (m : E.Matches M c) (hP : E.OnCurve (x, y)) (hx : x ≠ 0) :
    toMontgomery c (E.add (x, y) (x, y)) = M.add (toMontgomery c (x, y)) (toMontgomery c (x, y)) := by
  obtain ⟨hc, hB⟩ := m.c_ne
  have h2 := h.two
  have hy : y ≠ 1 := fun e => hx ((x_eq_zero hP).2 (.inl e))
  have hy' : 1 + y ≠ 0 := fun e => hx ((x_eq_zero hP).2 (.inr (by linear_combination e)))
  have n := sub_ne_zero.2 hy.symm
  have had := a_sub_d_ne (E := E)
  have hv : c * ((1 + y) / (1 - y)) / x ≠ -(c * ((1 + y) / (1 - y)) / x) := by
    rw [Ne, eq_neg_iff_add_eq_zero, ← two_mul]; simp [*]
  obtain ⟨hg, hf⟩ := den_ne hP hP
  rw [OnCurve] at hP
  have f : 1 - E.d * x * x * y * y - (y * y - E.a * x * x) = 2 * ((1 - y) * (1 + y)) := by linear_combination hP
  have hy₃ : (y * y - E.a * x * x) / (1 - E.d * x * x * y * y) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq hf, eq_comm, ← sub_eq_zero, f]; simp [*]
  have u : (1 + (y * y - E.a * x * x) / (1 - E.d * x * x * y * y)) /
      (1 - (y * y - E.a * x * x) / (1 - E.d * x * x * y * y)) = y ^ 2 * (1 - E.d * x ^ 2) / ((1 - y) * (1 + y)) := by
    rw [one_add_div hf, one_sub_div hf, div_div_div_cancel_right₀ hf, f]
    linear_combination (norm := (field_simp; ring)) -1 / (2 * ((1 - y) * (1 + y))) * hP
  have l : (3 * ((1 + y) / (1 - y)) ^ 2 + 2 * M.A * ((1 + y) / (1 - y)) + 1) /
      (2 * M.B * (c * ((1 + y) / (1 - y)) / x)) = c * (2 + y - E.d * x ^ 2 * y) / (2 * x) := by
    rw [m.eq.1, m.eq.2]
    linear_combination (norm := (field_simp; ring)) c * (y + 2) / (2 * x * (1 - y) * (1 + y)) * hP
  have U : M.B * (c * (2 + y - E.d * x ^ 2 * y) / (2 * x)) ^ 2 - M.A - (1 + y) / (1 - y) - (1 + y) / (1 - y) =
      y ^ 2 * (1 - E.d * x ^ 2) / ((1 - y) * (1 + y)) := by
    rw [m.eq.1, m.eq.2]
    linear_combination (norm := (field_simp; ring))
      (E.d * x ^ 2 * y ^ 2 - y ^ 2 - 4 * y - 4) / (x ^ 2 * (E.a - E.d) * (1 - y) * (1 + y)) * hP
  simp only [toMontgomery, add, Montgomery.add, hy, hy₃, hv, and_false, ite_false, ite_true, u, l, U]
  congr 2
  rcases eq_or_ne y 0 with rfl | h0
  · simp; field_simp; ring
  · rw [show x * y + x * y = 2 * x * y by ring, div_div_eq_mul_div]; field_simp; ring

/-- The map to the Montgomery curve is a homomorphism. -/
theorem Matches.map_add (m : E.Matches M c) {P Q : F × F} (h₁ : E.OnCurve P) (h₂ : E.OnCurve Q) :
    toMontgomery c (E.add P Q) = M.add (toMontgomery c P) (toMontgomery c Q) := by
  obtain ⟨x₁, y₁⟩ := P
  obtain ⟨x₂, y₂⟩ := Q
  have := m.smooth
  have comm {P Q} (h₁ : E.OnCurve P) (h₂ : E.OnCurve Q) :
      M.add (toMontgomery c P) (toMontgomery c Q) = M.add (toMontgomery c Q) (toMontgomery c P) :=
    congrArg Subtype.val (add_comm (G := M.Point) ⟨_, m.onCurve h₁⟩ ⟨_, m.onCurve h₂⟩)
  have zero {x} (hP : E.OnCurve (x, 1)) (Q) :
      toMontgomery c (E.add (x, 1) Q) = M.add (toMontgomery c (x, 1)) (toMontgomery c Q) := by
    rw [(x_eq_zero hP).2 (.inl rfl)]; simp [add, toMontgomery, Montgomery.add]
  rcases eq_or_ne y₁ 1 with rfl | n₁
  · exact zero h₁ _
  rcases eq_or_ne y₂ 1 with rfl | n₂
  · rw [add_comm', comm h₁ h₂]; exact zero h₂ _
  rcases eq_or_ne y₁ y₂ with rfl | n
  · have : (x₂ + x₁) * (x₂ - x₁) * (E.a - E.d * y₁ ^ 2) = 0 := by
      rw [OnCurve] at h₁ h₂; linear_combination h₂ - h₁
    rw [mul_eq_zero_iff_right (a_sub_ne _), mul_eq_zero] at this
    rcases eq_or_ne (x₂ + x₁) 0 with e | e
    · obtain rfl := eq_neg_of_add_eq_zero_left e
      have : (y₁ * y₁ - E.a * x₁ * -x₁) / (1 - E.d * x₁ * -x₁ * y₁ * y₁) = 1 := by
        rw [div_eq_one_iff_eq (den_ne h₁ h₂).2]; rw [OnCurve] at h₁; linear_combination h₁
      simp only [toMontgomery, add, Montgomery.add, this, n₁, div_neg, neg_neg, and_self, ite_true, ite_false]
    · obtain rfl := sub_eq_zero.1 (this.resolve_left e)
      exact m.add_self h₁ (by rintro rfl; simp at e)
  rcases eq_or_ne x₂ 0 with rfl | hx
  · rw [add_comm', comm h₁ h₂]
    refine m.add_of_ne h₂ h₁ (fun e => ?_) n₂ n.symm
    have := (x_eq_zero h₁).1 e; have := (x_eq_zero h₂).1 rfl; grind
  · exact m.add_of_ne h₁ h₂ hx n₁ n

/-- The points of the curve. -/
abbrev Point (E : Edwards F) := {P // E.OnCurve P}

instance : Zero E.Point := ⟨⟨(0, 1), by simp [OnCurve]⟩⟩
instance : Neg E.Point := ⟨fun P => ⟨neg P.1, by simpa [neg, OnCurve] using P.2⟩⟩
instance : Add E.Point := ⟨fun P Q => ⟨E.add P.1 Q.1, onCurve_add P.2 Q.2⟩⟩

def Matches.equiv (m : E.Matches M c) : E.Point ≃ M.Point where
  toFun P := ⟨toMontgomery c P.1, m.onCurve P.2⟩
  invFun P := ⟨ofMontgomery c P.1, (m.right_inv P.2).1⟩
  left_inv P := Subtype.ext (m.left_inv P.2)
  right_inv P := Subtype.ext (m.right_inv P.2).2

omit [DecidableEq F] in
/-- SP 800-186, B.1. -/
theorem matches_montgomery : E.Matches ⟨2 * (E.a + E.d) / (E.a - E.d), 4 / (E.a - E.d)⟩ 1 := by
  have := a_sub_d_ne (E := E)
  constructor <;> field_simp <;> ring

noncomputable instance : AddCommGroup E.Point :=
  have m := matches_montgomery (E := E)
  have := m.smooth
  groupOfInjective m.equiv m.equiv.injective (Subtype.ext (ite_eq_left rfl))
    (fun P Q => Subtype.ext (m.map_add P.2 Q.2))
    (fun ⟨(x, y), _⟩ => Subtype.ext (show toMontgomery 1 (-x, y) = Montgomery.neg (toMontgomery 1 (x, y)) by
      simp only [toMontgomery]; split_ifs <;> simp [Montgomery.neg, div_neg]))

/-- The birational map is an isomorphism of groups. -/
def Matches.addEquiv (m : E.Matches M c) : have := m.smooth; E.Point ≃+ M.Point :=
  have := m.smooth
  ⟨m.equiv, fun P Q => Subtype.ext (m.map_add P.2 Q.2)⟩

theorem Point.val_nsmul (k : ℕ) (P : E.Point) : (k • P).1 = E.mul k P.1 :=
  (iterate_nsmul (fun a (P : E.Point) => a = P.1) rfl rfl (by rintro _ _ P Q rfl rfl; rfl) k).symm

/-! ## Extended coordinates -/

/-- `r` represents the point `P`. -/
structure Represents (r : Extended F) (P : E.Point) : Prop where
  z : r.z ≠ 0
  x : r.x = P.1.1 * r.z
  y : r.y = P.1.2 * r.z
  t : r.t = P.1.1 * P.1.2 * r.z

omit [DecidableEq F] h in
theorem Represents.ofAffine (P : E.Point) : Represents (.ofAffine P.1) P :=
  ⟨one_ne_zero, (mul_one _).symm, (mul_one _).symm, (mul_one _).symm⟩

omit [DecidableEq F] h in
theorem Represents.toAffine {r : Extended F} {P : E.Point} (hr : Represents r P) : r.toAffine = P.1 := by
  simp [Extended.toAffine, hr.x, hr.y, hr.z]

omit [DecidableEq F] h in
theorem Represents.neg {r : Extended F} {P : E.Point} (hr : Represents r P) : Represents r.neg (-P) :=
  ⟨hr.z, show -r.x = -P.1.1 * r.z by simp [hr.x], hr.y, show -r.t = -P.1.1 * P.1.2 * r.z by simp [hr.t]⟩

omit [DecidableEq F] in
theorem Represents.add {r s : Extended F} {P Q : E.Point} (hr : Represents r P) (hs : Represents s Q) :
    Represents (E.addExtended r s) (P + Q) := by
  obtain ⟨⟨x₁, y₁⟩, h₁⟩ := P
  obtain ⟨⟨x₂, y₂⟩, h₂⟩ := Q
  obtain ⟨hg, hf⟩ := den_ne h₁ h₂
  have := hr.z; have := hs.z
  have e : E.addExtended r s = let k := r.z * s.z
      let (f, g) := (1 - E.d * x₁ * x₂ * y₁ * y₂, 1 + E.d * x₁ * x₂ * y₁ * y₂)
      let (e, h) := (x₁ * y₂ + x₂ * y₁, y₁ * y₂ - E.a * x₁ * x₂)
      ⟨e * f * k ^ 2, g * h * k ^ 2, f * g * k ^ 2, e * h * k ^ 2⟩ := by
    simp only [addExtended, hr.x, hr.y, hr.t, hs.x, hs.y, hs.t]; congr 1 <;> ring
  rw [e]
  change Represents _ ⟨(_ / _, _ / _), _⟩
  constructor <;> simp only <;> generalize 1 + E.d * x₁ * x₂ * y₁ * y₂ = g at hg ⊢ <;>
    generalize 1 - E.d * x₁ * x₂ * y₁ * y₂ = f at hf ⊢ <;> field_simp
  simp [*]

theorem Represents.mul {r : Extended F} {P : E.Point} (hr : Represents r P) (k : ℕ) :
    Represents (E.mulExtended k r) (k • P) :=
  iterate_nsmul Represents (.ofAffine 0) hr (fun _ _ _ _ => .add) k

end Standards.Edwards
