import Proof.Sum
import Proof.Sharp.Derive

/-! # The total branch: image and collisions -/
namespace HashToGroup.Proof.Consts
open NistP Finset
open scoped Classical

variable {C : Curve} (k : Consts C)

private theorem fibre_signs {P : C.Point} (hP : P ≠ 0) :
    2 * (fibre k.mapTotal P : ℤ) = k.signDirect P + k.signOther P + 2
      + if xOf P = k.x0 then (if k.IsP0 P then 1 else -1) else 0 := by
  have he := k.eta_ne_zero
  have h1 := sub_ne_zero.2 (k.x_ne_x1 hP).symm
  have a : IsSquare ((xOf P - k.x0) / k.eta) ↔ IsSquare (xOf P - k.x0) :=
    ⟨fun h => by simpa [he] using h.mul k.eta_isSquare, fun h => h.div k.eta_isSquare⟩
  have b : IsSquare (k.eta / (k.x1 - xOf P)) ↔ IsSquare (k.x1 - xOf P) :=
    ⟨fun h => by simpa [he] using k.eta_isSquare.div h, fun h => k.eta_isSquare.div h⟩
  have c {y : C.F} (h : y ≠ 0) : quadraticChar C.F y = if IsSquare y then 1 else -1 := by
    split_ifs with q
    exacts [(quadraticChar_one_iff_isSquare h).2 q, quadraticChar_neg_one_iff_not_isSquare.2 q]
  rw [k.fibre_mapTotal hP, signDirect, signOther, c h1]
  simp only [a, b]
  by_cases h0 : xOf P = k.x0
  · rw [h0]; simp only [sub_self, MulChar.map_zero, if_true]; split_ifs <;> simp_all
  · rw [c (sub_ne_zero.2 h0)]; simp only [h0, if_false]; split_ifs <;> simp_all

/-- The points that the total branch misses: the identity and the class with both signs -1. -/
theorem card_missed : 4 * (#{P | fibre k.mapTotal P = 0} : ℤ) = C.p + 5 - 3 * trace C + k.crossSum := by
  have : ({P | fibre k.mapTotal P = 0} : Finset _) = insert 0 (k.signClass (-1) (-1)) := by
    ext P
    by_cases hP : P = 0
    · simp [hP, fibre_mapTotal_zero]
    have h := k.fibre_signs hP
    simp only [signClass, mem_filter, mem_univ, true_and, mem_insert, hP, false_or, ne_eq, not_false_eq_true]
    by_cases hx : xOf P = k.x0
    · obtain ⟨e1, e2⟩ := k.signs_x0 hx
      simp only [hx, if_true, not_true, false_and, iff_false] at h ⊢
      split_ifs at h <;> omega
    · have := k.signDirect_cases hx; have := k.signOther_cases hP
      simp only [hx, if_false, not_false_eq_true, true_and] at h ⊢
      omega
  rw [this, card_insert_of_notMem (by simp [signClass]), Nat.cast_add, mul_add, k.card_signClasses.2.1]
  ring

/-- The collisions of the total branch. -/
theorem collisions_mapTotal : 2 * (collisions k.mapTotal : ℤ) = 3 * C.p + 1 + trace C + k.crossSum := by
  have sq (P : C.Point) : (fibre k.mapTotal P : ℤ) ^ 2
      = 3 * fibre k.mapTotal P - 2 + 2 * if fibre k.mapTotal P = 0 then 1 else 0 := by
    have := k.fibre_mapTotal_le P
    generalize fibre k.mapTotal P = m at this
    interval_cases m <;> simp
  have s : ∑ P, (fibre k.mapTotal P : ℤ) = C.p := by
    have := sum_fibre k.mapTotal; rw [card_F] at this; exact_mod_cast this
  have m := k.card_missed
  rw [collisions_eq, Nat.cast_sum]
  simp only [Nat.cast_pow, sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, s, sum_boole, sum_const, card_univ,
    card_point, nsmul_eq_mul]
  unfold trace at *
  omega

theorem collisions_mapTotal_le : (collisions k.mapTotal : ℝ) ≤ (3 * C.p + 1) / 2 + 19 * √(C.p : ℝ) := by
  have h : 2 * (collisions k.mapTotal : ℝ) = 3 * C.p + 1 + trace C + k.crossSum := by exact_mod_cast k.collisions_mapTotal
  linarith [(abs_le.1 k.abs_crossSum_le).2, (abs_le.1 (abs_trace_le C)).2]

/-- The total branch reaches three quarters of the points. -/
theorem abs_card_missed_sub_le : |(#{P | fibre k.mapTotal P = 0} : ℝ) - C.n / 4| ≤ 10 * √(C.p : ℝ) + 1 := by
  have h : 4 * (#{P | fibre k.mapTotal P = 0} : ℝ) = C.p + 5 - 3 * trace C + k.crossSum := by
    exact_mod_cast k.card_missed
  have t : (trace C : ℝ) = C.p + 1 - C.n := by simp [trace]
  obtain ⟨a, b⟩ := abs_le.1 k.abs_crossSum_le
  obtain ⟨c, d⟩ := abs_le.1 (abs_trace_le C)
  rw [abs_le]; constructor <;> linarith

/-- By itself the total branch is at distance about one quarter from uniform. -/
theorem abs_tv_mapTotal_sub_le : |tv k.mapTotal - 1 / 4| ≤ (12 * √(C.p : ℝ) + 2) / C.n := by
  have hp : (3 : ℝ) < C.p := by exact_mod_cast C.three_lt_p
  have hn : (0 : ℝ) < C.n := by exact_mod_cast C.n_pos
  have t : |(C.p : ℝ) - C.n| ≤ 2 * √(C.p : ℝ) + 1 := by
    have := abs_le.1 (abs_trace_le C)
    simp only [trace] at this; push_cast at this
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have pt (P : C.Point) : |max (1 / (C.n : ℝ) - (fibre k.mapTotal P : ℝ) / C.p) 0
      - (if fibre k.mapTotal P = 0 then 1 else 0) / C.n| ≤ |(C.p : ℝ) - C.n| / (C.n * C.p) * fibre k.mapTotal P := by
    split_ifs with h
    · simp [h]
    · have h1 : (1 : ℝ) ≤ fibre k.mapTotal P := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      rw [zero_div, sub_zero, abs_of_nonneg (le_max_right _ _)]
      refine max_le ?_ (by positivity)
      calc _ ≤ 1 / (C.n : ℝ) - 1 / C.p := by gcongr
        _ = (C.p - C.n) / (C.n * C.p) * 1 := by field_simp
        _ ≤ _ := by gcongr; exact le_abs_self _
  have s := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun P _ => pt P)
  rw [sum_sub_distrib, ← sum_div, sum_boole, ← mul_sum, sum_fibre_cast, card_F] at s
  rw [tv_eq_sum_pos, card_point, card_F]
  have m := k.abs_card_missed_sub_le
  generalize (#{P | fibre k.mapTotal P = 0} : ℝ) = M at s m
  have e : M / C.n - 1 / 4 = (M - C.n / 4) / C.n := by field_simp
  refine (abs_sub_le _ (M / C.n) _).trans ?_
  rw [e, abs_div, abs_of_pos hn]
  calc _ ≤ |(C.p : ℝ) - C.n| / (C.n * C.p) * C.p + (10 * √(C.p : ℝ) + 1) / C.n := by gcongr
    _ = (|(C.p : ℝ) - C.n| + (10 * √(C.p : ℝ) + 1)) / C.n := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hn.le

/-- The total branch twice; the leading term is 1 / sqrt (2p). -/
theorem tv_mapTotal_add_mapTotal_le :
    tv (fun c : C.F × C.F => k.mapTotal c.1 + k.mapTotal c.2)
      ≤ (2 * √(C.p : ℝ) + 3) * √(C.n * ((3 * C.p + 1) / 2 + 19 * √(C.p : ℝ)) - C.p ^ 2) / (2 * C.p * C.p) := by
  refine (k.tv_mapTotal_add_le k.mapTotal).trans ?_
  have := k.collisions_mapTotal_le
  rw [card_F]; gcongr

end HashToGroup.Proof.Consts
