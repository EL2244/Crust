import WordEquations.Descent
import WordEquations.Squares.Tribonacci

/-!
# An upper bound, and squares (Lemmas 5.3 and 5.4)

Four divisibility conditions leave v = u², and wrong values that begin at order u⁴. What is missing is a relation that
holds whenever v ≤ u², and that forces v = O(u³). It comes from asking for a row of three adjacent points in the horn.
-/

namespace WordEquations

variable {m u v : ℤ} {P : Triple}

/-- The nine triples (5.1) are admissible: those linked to P, to P + e and to P + 2e. -/
def Row (m : ℤ) (P : Triple) : Prop := ∀ j : ℕ, j < 3 → Linked (Admissible m) (P + j • e)

/-- The relation Bound(u, v): for m = 300u, there is a row that reaches as far as `v`. -/
def Bound (u v : ℤ) : Prop := ∃ x y z : ℕ, v ≤ x ∧ Row (300 * u) ![x, y, z]

/-! ## A row cannot go beyond order m³ -/

/-- The second difference of the cubic form has degree one. -/
theorem N_second_difference (P : Triple) :
    N (P + 2 • e) - 2 * N (P + 1 • e) + N (P + 0 • e) = 2 * P 0 + 4 * P 1 + 6 * P 2 + 6 := by
  simp only [N_eq, Pi.add_apply, Pi.smul_apply]
  simp [e]
  ring

theorem Row.le_entry (h : Row m P) (i : Fin 3) : m ≤ P i := by
  simpa using (h 0 (by omega)).1.le_entry i

/-- So the bound on N passes to P itself. -/
theorem Row.first_lt (h : Row m P) : P 0 < 10 ^ 5 * m ^ 3 := by
  have inside (j) (hj : j < 3) := abs_lt.1 (horn (h j hj))
  have hm : 1 ≤ m := (h 0 (by omega)).1.1
  linarith [N_second_difference P, (inside 0 (by omega)).2, (inside 1 (by omega)).1, (inside 2 (by omega)).2,
    h.le_entry 1, h.le_entry 2]

/-- **Lemma 5.3(a).** The relation Bound(u, v) forces v = O(u³). -/
theorem Bound.le_cube (h : Bound u v) (hu : 1 ≤ u) : v ≤ 3 * 10 ^ 12 * u ^ 3 := by
  obtain ⟨x, y, z, reach, row⟩ := h
  have far : (x : ℤ) < 10 ^ 5 * (300 * u) ^ 3 := row.first_lt
  have : 0 < u ^ 3 := pow_pos hu 3
  linarith

/-! ## A row can reach order m² -/

/-- Lemma 3.5 for three linked triples. -/
theorem linked_of_nested_iterate {k : ℕ} (hm : 1 ≤ m) (h : Linked (Nested m) (S^[k] P)) : Linked (Admissible m) P := by
  obtain ⟨h₀, h₁, h₂⟩ := h
  rw [link₁_commute.iterate_right k] at h₁
  rw [link₂_commute.iterate_right k] at h₂
  exact ⟨admissible_of_nested_iterate hm h₀, admissible_of_nested_iterate hm h₁, admissible_of_nested_iterate hm h₂⟩

/-- The triples linked to Q = 200u (7, 4, 2) are nested, and stay so if each entry of Q moves by at most 4u. -/
theorem linked_nested_near {d : Triple} (hu : 1 ≤ u) (small : ∀ i, |d i| ≤ 4 * u) :
    Linked (Nested (300 * u)) (![1400 * u, 800 * u, 400 * u] + d) := by
  have := abs_le.1 (small 0)
  have := abs_le.1 (small 1)
  have := abs_le.1 (small 2)
  simp only [Linked, Nested, link₁_eq, link₂_eq, Pi.add_apply, Matrix.cons_val]
  omega

/-- Run the algorithm backwards from three points near Q, chosen so that they end one unit apart. -/
theorem exists_far_row (hu : 1 ≤ u) : ∃ P, u ^ 2 ≤ P 0 ∧ Row (300 * u) P := by
  obtain ⟨k, small, stretch⟩ := exists_number_of_steps hu
  let Q : Triple := ![1400 * u, 800 * u, 400 * u]
  refine ⟨S.symm^[k] Q, ?_, fun j hj => ?_⟩
  · calc u ^ 2 ≤ u * (1400 * u) := by linarith [sq_nonneg u]
      _ ≤ (S.symm^[k] Q) 0 := stretch Q (by simp [Q, Fin.forall_fin_succ]; omega)
  · have near : Linked (Nested (300 * u)) (S^[k] (S.symm^[k] Q + j • e)) := by
      rw [iterate_map_add, iterate_map_nsmul, Function.LeftInverse.iterate S.apply_symm_apply]
      refine linked_nested_near hu fun i => ?_
      have := abs_le.1 (small i)
      rw [Pi.smul_apply, nsmul_eq_mul, abs_le]
      interval_cases j <;> omega
    exact linked_of_nested_iterate (by omega) near

/-- **Lemma 5.3(b).** The relation Bound(u, v) holds whenever v ≤ u². -/
theorem bound_of_le_sq (hu : 1 ≤ u) (h : v ≤ u ^ 2) : Bound u v := by
  obtain ⟨P, far, row⟩ := exists_far_row hu
  have natural (i) : ((P i).toNat : ℤ) = P i := by have := row.le_entry i; omega
  refine ⟨(P 0).toNat, (P 1).toNat, (P 2).toNat, by omega, ?_⟩
  rwa [natural, natural, natural, show ![P 0, P 1, P 2] = P by ext i; fin_cases i <;> rfl]

/-! ## From the upper bound to squares -/

/-- The four divisibility conditions determine 6v modulo u(u + 1)(u + 2)(u + 3). The cofactor is the third difference of
the four quotients. -/
theorem product_dvd_of_four_conditions (h : ∀ j : ℕ, j < 4 → u + j ∣ v + j * u) :
    u * (u + 1) * (u + 2) * (u + 3) ∣ 6 * (v - u ^ 2) := by
  obtain ⟨q₀, h₀⟩ := h 0 (by omega)
  obtain ⟨q₁, h₁⟩ := h 1 (by omega)
  obtain ⟨q₂, h₂⟩ := h 2 (by omega)
  obtain ⟨q₃, h₃⟩ := h 3 (by omega)
  push_cast at h₀ h₁ h₂ h₃
  exact ⟨q₀ - 3 * q₁ + 3 * q₂ - q₃, by
    linear_combination (u + 1) * (u + 2) * (u + 3) * h₀ - 3 * u * (u + 2) * (u + 3) * h₁
      + 3 * u * (u + 1) * (u + 3) * h₂ - u * (u + 1) * (u + 2) * h₃⟩

/-- For u ≥ K, the bound of order u³ lies below all the wrong values. -/
def K : ℕ := 2 * 10 ^ 13

/-- **Lemma 5.4.** For large `u`, the bound and four divisibility conditions single out the square. -/
theorem eq_sq_iff (hu : K ≤ u) (hv : 0 ≤ v) : v = u ^ 2 ↔ Bound u v ∧ ∀ j : ℕ, j < 4 → u + j ∣ v + j * u := by
  have large : 2 * 10 ^ 13 ≤ u := hu
  have pos : 1 ≤ u := by omega
  refine ⟨fun h => ⟨bound_of_le_sq pos h.le, fun j _ => ⟨u, by rw [h]; ring⟩⟩, fun ⟨bound, dvd⟩ => ?_⟩
  have small : |6 * (v - u ^ 2)| < u * (u + 1) * (u + 2) * (u + 3) :=
    calc |6 * (v - u ^ 2)| < 2 * 10 ^ 13 * u * u * u := by
          have : u ^ 2 ≤ u ^ 3 := pow_le_pow_right₀ pos (by omega)
          have : 0 < u ^ 2 := pow_pos pos 2
          have := bound.le_cube pos
          rw [abs_lt]
          constructor <;> linarith
      _ ≤ u * (u + 1) * (u + 2) * (u + 3) := by gcongr <;> omega
  have := Int.eq_zero_of_abs_lt_dvd (product_dvd_of_four_conditions dvd) small
  omega

end WordEquations
