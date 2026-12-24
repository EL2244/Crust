import DelsarteLimit.Contours.Cauchy
import DelsarteLimit.Excess.Light

/-! # Positive terms cannot cancel (Proposition 10.4, Step 2)

By Cauchy's formula, the terms whose contours pass on one side of a real point must cancel there, down to the largest
excess. These are the bulk terms of one side, which are all positive, and the lightest terms of the other, which are
small. -/

open Set Real Filter Topology

namespace DelsarteLimit.Sheet

variable (U : Sheet) (e : Edge) {a s M : ℝ} {N j : ℕ}

variable {U} in
/-- With the sign `+1`, every folded term is positive on the real axis, and it is as large as the monomial by which it
is measured. -/
theorem Margin.le_re_term (h : U.Margin a) (hs : s ∈ Icc 0 1) (hN : 0 < N) (hj : j ≤ N) :
    0 ≤ (U.term N 1 (fun _ => 0) e j s).re ∧
      (e.order N j < 1 / 2 → a * exp (N * U.height e (e.order N j) s) ≤ (U.term N 1 (fun _ => 0) e j s).re) := by
  have near := h.nearlyReal s hs s (Metric.mem_ball_self h.pos)
  have hr := near.right _ (U.twist_mem N 1)
  have hl := (le_add_of_nonneg_right (by positivity)).trans (near.left _ (U.twist_mem N 1))
  rw [← (U.re_right hs _).2] at hr
  have mem := ofReal_mem_extendedHalfDisc U.ρ_pos hs
  have real (u v : ℝ) : ((u : ℂ) ^ (N - j) * (v : ℂ) ^ j).re = u ^ (N - j) * v ^ j := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have pos₁ := near.pos e
  have pos₀ := pos₁.trans_le (near.le e)
  -- The right half is positive. So is the left half of an `A`-term.
  have direct : (U.monomial e N j s).re = exp (N * U.height e (j / N) s) := by
    rw [height, ← pow_mul_pow_eq_exp pos₀ pos₁ hN hj, ← real, U.ofReal_norm_P₀ e hs, U.ofReal_norm_P₁ e hs, monomial]
  have expand : (U.term N 1 (fun _ => 0) e j s).re = (U.right (U.twist N 1) s).re * exp (N * U.height e (j / N) s) +
      (U.left (U.twist N 1) s).re * (U.mirror N j s e).re := by
    simp [term, (U.regular_monomial e N j).3 s mem, (U.regular_mirror e N j).3 s mem, direct]
  have heavy (he : e = .outer) : (U.mirror N j s e).re = exp (N * U.height e (1 - j / N) s) := by
    subst he
    rw [mirror, ← U.ofReal_norm_P₀ _ hs, ← U.ofReal_norm_P₁ _ hs, real, pow_mul_pow_eq_exp pos₁ pos₀ hN hj, height]
    congr 2; ring
  -- The left half of a `B`-term may be negative, but the right half outweighs it.
  have folded : -exp (N * U.height e (j / N) s) ≤ (U.mirror N j s e).re := by
    cases e
    · refine le_of_eq_of_le ?_ (abs_le.1 (Complex.abs_re_le_norm _)).1
      rw [← near.norm_monomial _ hN hj]; simp [mirror, monomial]
    · rw [heavy rfl]; exact (neg_nonpos.2 (exp_pos _).le).trans (exp_pos _).le
  have ha := h.pos
  have pos := exp_pos (N * U.height e (j / N) s)
  have main : a * exp (N * U.height e (j / N) s) ≤ (U.term N 1 (fun _ => 0) e j s).re := by rw [expand]; nlinarith
  refine ⟨(mul_pos ha pos).le.trans main, fun lt => ?_⟩
  rcases e.order_cases hN j with ⟨-, -, eq⟩ | ⟨-, -, ⟨he, eq⟩ | ⟨-, eq⟩⟩
  · rwa [eq]
  · rw [eq, expand, heavy he]; nlinarith [exp_pos (N * U.height e (1 - j / N) s)]
  · linarith

theorem cauchyPart_add_other (σ s : ℝ) (f : ℂ → ℂ) : cauchyPart σ s f e + cauchyPart σ s f e.other = (f s).re := by
  cases e <;> simp [cauchyPart, Edge.other]

variable {U} in
/-- Each term puts its whole value into one of the two Cauchy integrals, up to an error of the size of its excess. -/
theorem Margin.cauchyPart_term_le (h : U.Margin a) {ε : ℝ} (hs : s ∈ Ioo 0 1) (hε : 0 < ε) :
    ∃ L > 0, ∀ N (I : U.Identity N) K, I.Bounded M K → ∀ j ≤ N,
      |I.coeff e j * cauchyPart U.σ s (U.term N 1 (fun _ => 0) e j)
        (if e.order N j < U.saddleWeight e s then e.other else e)| ≤ L * (K * exp (ε * N)) := by
  obtain ⟨L, hL, bound⟩ := U.cauchyPart_le e hs hε
  have ha := h.pos
  refine ⟨L * a⁻¹, by positivity, fun N I K hI j hj => ?_⟩
  rw [abs_mul, abs_of_nonneg (I.nonneg e j)]
  refine (mul_le_mul_of_nonneg_left (bound _ (e.order_mem hI.length_pos hj) _ U.ρ_pos _ _ _
    (U.admissible_term e abs_one le_rfl admissible_zero hj)
    (h.dominated e abs_one hI.length_pos hj)) (I.nonneg e j)).trans ?_
  calc _ = L * a⁻¹ * (I.excess e j * exp (ε * N)) := by rw [Identity.excess]; ring
    _ ≤ _ := by gcongr; exact hI.le e j hj

variable {U} in
/-- The two sides of the identity have the same Cauchy integral over either edge. -/
theorem Identity.sum_cauchyPart (I : U.Identity N) (hs : s ∈ Ioo 0 1) (edge : Edge) :
    ∑ i ∈ Finset.range (N + 1), I.coeff e i * cauchyPart U.σ s (U.term N 1 (fun _ => 0) e i) edge =
      ∑ i ∈ Finset.range (N + 1), I.coeff e.other i * cauchyPart U.σ s (U.term N 1 (fun _ => 0) e.other i) edge := by
  have admissible (e' : Edge) (i) (hi : i ∈ Finset.range (N + 1)) :=
    U.admissible_term e' abs_one le_rfl admissible_zero (show i ≤ N by grind)
  rw [← U.cauchyPart_sum _ hs _ _ _ (admissible e), ← U.cauchyPart_sum _ hs _ _ _ (admissible e.other)]
  simp only [I.sum_term e]

/-- The bounds (10.5) and (10.6). At a real point of the ring, a bulk term is at most `K` times the sheet or the bound
of Step 1, whichever is higher. -/
theorem bulk_le (hM : 0 < M) :
    ∃ c > 0, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ g > 0, U.height e.other 0 s - U.level e.other 0 - c < g →
      ∀ᶠ N in atTop, ∀ (I : U.Identity N) K, I.Bounded M K → ∀ j ≤ N, e.order N j ∈ Ioo (U.saddleWeight e s) (1 / 2) →
        I.coeff e j * exp (N * U.height e (e.order N j) s) ≤ K * exp (N * g) := by
  obtain ⟨a, margin⟩ := U.exists_margin
  have ha := margin.pos
  obtain ⟨c, hc, light⟩ := U.light_le e.other hM
  refine ⟨c, hc, fun s hs g hg above => ?_⟩
  have hs' := Ioo_subset_Icc_self hs
  obtain ⟨ε, lt, εg⟩ := exists_between (max_lt hg above)
  obtain ⟨hε, above⟩ := max_lt_iff.1 lt
  obtain ⟨L, hL, own⟩ := margin.cauchyPart_term_le (M := M) e hs hε
  obtain ⟨L', hL', other⟩ := margin.cauchyPart_term_le (M := M) e.other hs hε
  filter_upwards [eventually_poly_le_exp (a⁻¹ * (L + L' + a⁻¹)) 1 (sub_pos.2 εg)] with N poly I K hI j hj bulk
  have hN := hI.length_pos
  specialize own N I K hI
  specialize other N I K hI
  have hE : 0 < K * exp (ε * N) := mul_pos hI.pos (exp_pos _)
  -- Take the Cauchy integral of each term over the other edge.
  let part (e' : Edge) (i : ℕ) := I.coeff e' i * cauchyPart U.σ s (U.term N 1 (fun _ => 0) e' i) e.other
  have value (e' : Edge) (i : ℕ) :=
    congrArg (I.coeff e' i * ·) (cauchyPart_add_other e U.σ s (U.term N 1 (fun _ => 0) e' i))
  simp only [mul_add] at value
  -- On the side `e` it is nearly zero or nearly the value of the term, which is positive.
  have lower (i) (hi : i ≤ N) : 0 ≤ part e i + L * (K * exp (ε * N)) := by
    have h := abs_le.1 (own i hi)
    have := mul_nonneg (I.nonneg e i) (margin.le_re_term e hs' hN hi).1
    split_ifs at h <;> simp only [part] <;> linarith [value e i, h.1, h.2]
  -- On the other side it is nearly zero or nearly the value of a light term, which is small by Step 1.
  have upper (i) (hi : i ∈ Finset.range (N + 1)) : part e.other i ≤ (L' + a⁻¹) * (K * exp (ε * N)) := by
    have hi : i ≤ N := by grind
    have h := abs_le.1 (other i hi)
    split_ifs at h with is_light
    · have small := (light N I K hI s hs' i hi is_light.le).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_left above.le N.cast_nonneg)) hI.pos.le)
      have size := (Complex.re_le_norm _).trans ((margin.tame _ (ofReal_mem_quarter hs')).norm_term_le_of_abs
        (ψ := fun _ => 0) (m := U.height e.other (e.other.order N i) s) e.other ha abs_one hN hi (by simp))
      rw [Edge.other_other] at h
      rw [mul_comm (N : ℝ) ε] at small
      simp only [part]
      linarith [value e.other i, h.1, mul_le_mul_of_nonneg_left size (I.nonneg e.other i),
        mul_le_mul_of_nonneg_left small (inv_pos.2 ha).le]
    · simp only [part]; linarith [h.2, mul_pos (inv_pos.2 ha) hE]
  -- The two sums are equal, so each summand on the side `e` is small.
  have single := le_sum_weights_add lower hj
  have total := Finset.sum_le_sum upper
  simp only [part, I.sum_cauchyPart e hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at single total
  -- For a bulk term, the summand is nearly the value.
  have error := (abs_le.1 (own j hj)).2
  rw [ite_eq_right (not_lt.2 bulk.1.le)] at error
  have size := mul_le_mul_of_nonneg_left ((margin.le_re_term e hs' hN hj).2 bulk.2) (I.nonneg e j)
  calc _ ≤ a⁻¹ * ((L + L' + a⁻¹) * (N + 1) * (K * exp (ε * N))) := by
        rw [le_inv_mul_iff₀ ha]
        linarith [value e j]
    _ ≤ exp ((g - ε) * N) * (K * exp (ε * N)) := by linarith [mul_le_mul_of_nonneg_right poly hE.le]
    _ = _ := by rw [mul_left_comm, ← exp_add]; congr 2; ring

end DelsarteLimit.Sheet
