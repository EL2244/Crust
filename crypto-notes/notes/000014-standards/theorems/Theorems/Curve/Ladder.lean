import Theorems.Curve.Chord

/-! Montgomery's formulas on the coordinate `u = x / z` alone. -/
namespace Standards.Montgomery
variable {F : Type} [Field F] [DecidableEq F] {M : Montgomery F} [h : M.Smooth] {a24 u v x₂ z₂ x₃ z₃ : F}

/-- The coordinate `u`, and 0 for the point at infinity. -/
def u₀ : Option (F × F) → F
  | none => 0
  | some (u, _) => u

/-- `(x : z)` is the coordinate `u` of the point in the projective line. -/
def HasU (x z : F) : Option (F × F) → Prop
  | none => x ≠ 0 ∧ z = 0
  | some (u, _) => z ≠ 0 ∧ x = u * z

omit [DecidableEq F] h in
theorem HasU.div {P : Option (F × F)} (e : HasU x₂ z₂ P) : x₂ / z₂ = u₀ P := by
  rcases P with _ | ⟨u, v⟩ <;> simp [u₀, e.1, e.2]

omit [DecidableEq F] in
private theorem tangent (e : M.OnCurve (some (u, v))) (hv : v ≠ 0) :
    M.B * ((3 * u ^ 2 + 2 * M.A * u + 1) / (2 * M.B * v)) ^ 2 - M.A - u - u = (u ^ 2 - 1) ^ 2 / (2 ^ 2 * M.B * v ^ 2) := by
  have := h.two; have := h.B
  rw [OnCurve] at e
  linear_combination (norm := (field_simp; ring)) -(M.A + 2 * u) / (M.B * v ^ 2) * e

theorem HasU.double (ha : 4 * a24 = M.A - 2) {R : M.Point} (e : HasU x₂ z₂ R.1) :
    HasU ((x₂ + z₂) ^ 2 * (x₂ - z₂) ^ 2)
      (((x₂ + z₂) ^ 2 - (x₂ - z₂) ^ 2) * ((x₂ + z₂) ^ 2 + a24 * ((x₂ + z₂) ^ 2 - (x₂ - z₂) ^ 2))) (R + R).1 := by
  have h2 := h.two; have hB := h.B
  change HasU _ _ (M.add R.1 R.1)
  obtain ⟨_ | ⟨u, v⟩, hR⟩ := R
  · obtain ⟨hx, rfl⟩ := e
    exact ⟨by simpa using hx, by simp⟩
  obtain ⟨hz, rfl⟩ := e
  have hR' : M.B * v ^ 2 = _ := hR
  rw [show ((u * z₂ + z₂) ^ 2 - (u * z₂ - z₂) ^ 2) * _ = 2 ^ 2 * M.B * v ^ 2 * z₂ ^ 4 by
      linear_combination -4 * z₂ ^ 4 * hR' + 4 * u ^ 2 * z₂ ^ 4 * ha,
    show (u * z₂ + z₂) ^ 2 * _ = (u ^ 2 - 1) ^ 2 * z₂ ^ 4 by ring]
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [add, neg_zero, and_self, ite_true]
    refine ⟨mul_ne_zero (pow_ne_zero _ fun e => h.A ?_) (pow_ne_zero _ hz), by simp⟩
    grind
  · have : v ≠ -v := by rw [Ne, eq_neg_iff_add_eq_zero, ← two_mul]; simp [*]
    simp only [add, this, and_false, ite_false, ite_true, tangent hR hv]
    exact ⟨by simp [*], by field_simp⟩

theorem HasU.add {R S : M.Point} (e₂ : HasU x₂ z₂ R.1) (e₃ : HasU x₃ z₃ S.1) (hD : (S - R).1 = some (u, v))
    (hu : u ≠ 0) :
    HasU (((x₃ - z₃) * (x₂ + z₂) + (x₃ + z₃) * (x₂ - z₂)) ^ 2)
      (u * ((x₃ - z₃) * (x₂ + z₂) - (x₃ + z₃) * (x₂ - z₂)) ^ 2) (R + S).1 := by
  have h2 := h.two; have hB := h.B
  rw [show (x₃ - z₃) * (x₂ + z₂) + _ = 2 * (x₂ * x₃ - z₂ * z₃) by ring,
    show (x₃ - z₃) * (x₂ + z₂) - _ = 2 * (x₃ * z₂ - x₂ * z₃) by ring]
  rw [sub_eq_add_neg] at hD
  change M.add S.1 (neg R.1) = _ at hD
  change HasU _ _ (M.add R.1 S.1)
  obtain ⟨_ | ⟨u₂, v₂⟩, hR⟩ := R <;> obtain ⟨_ | ⟨u₃, v₃⟩, hS⟩ := S
  · cases hD
  · obtain ⟨hx, rfl⟩ := e₂; obtain ⟨hz, rfl⟩ := e₃; cases hD
    exact ⟨by simp [*], by ring⟩
  · obtain ⟨hx, rfl⟩ := e₃; obtain ⟨hz, rfl⟩ := e₂; cases hD
    exact ⟨by simp [*], by ring⟩
  obtain ⟨hz₂, rfl⟩ := e₂; obtain ⟨hz₃, rfl⟩ := e₃
  have hR' : M.B * v₂ ^ 2 = _ := hR
  have hS' : M.B * v₃ ^ 2 = _ := hS
  rcases eq_or_ne u₂ u₃ with rfl | n
  · have n : v₃ ≠ v₂ := by rintro rfl; simp [Montgomery.add, neg] at hD
    obtain rfl : v₂ = -v₃ := by
      have : M.B * ((v₃ - v₂) * (v₂ + v₃)) = 0 := by linear_combination hS' - hR'
      simpa [hB, sub_ne_zero.2 n, ← eq_neg_iff_add_eq_zero] using this
    have hv : v₃ ≠ 0 := by rintro rfl; simp at n
    simp only [Montgomery.add, neg, neg_neg, n, and_false, ite_false, ite_true, tangent hS hv, and_self,
      Option.some.injEq, Prod.mk.injEq] at hD ⊢
    refine ⟨?_, by ring⟩
    rw [show u₂ * z₂ * (u₂ * z₃) - z₂ * z₃ = (u₂ ^ 2 - 1) * (z₂ * z₃) by ring]
    have : u₂ ^ 2 - 1 ≠ 0 := fun e => hu (by simp [← hD.1, e])
    simp [*]
  · have n' := sub_ne_zero.2 n; have n'' := sub_ne_zero.2 n.symm
    simp only [Montgomery.add, neg, n, n.symm, false_and, ite_false, Option.some.injEq, Prod.mk.injEq] at hD ⊢
    rw [show u₃ * z₃ * z₂ - u₂ * z₂ * z₃ = (u₃ - u₂) * (z₂ * z₃) by ring]
    refine ⟨by simp [*], ?_⟩
    rw [← hD.1, ← neg_div_neg_eq (-v₂ - v₃), neg_sub u₂]
    field_simp
    obtain ⟨T, hT⟩ : ∃ T, T = M.B * v₂ ^ 2 + M.B * v₃ ^ 2 + (u₂ ^ 3 + M.A * u₂ ^ 2 + u₂) +
      (u₃ ^ 3 + M.A * u₃ ^ 2 + u₃) - 2 * (u₃ - u₂) ^ 2 * (M.A + u₂ + u₃) := ⟨_, rfl⟩
    linear_combination (norm := (subst hT; ring1)) -(T - 4 * M.B * v₃ ^ 2) * hR' -
      (T - 4 * (u₂ ^ 3 + M.A * u₂ ^ 2 + u₂)) * hS'

end Standards.Montgomery
