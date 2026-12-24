import AaronsonAmbainis.Concentration.AllLevels

/-! # Exponential tails

Theorem 6.1(b) and Proposition 7.3. When the expected weights are small, the tail halves with each small step upward. -/

noncomputable section
namespace AaronsonAmbainis
open Finset

variable {Ω : ProductSpace} {F f : Ω → ℝ} {U W : Ω → Ω.Coord → ℝ} {L m θ τ ξ ε : ℝ} {k : ℕ}

namespace FallsAndRises

/-- Only an input above `θ` can fall through the levels above `θ`, and its falls add up to at most `L`. -/
theorem changes_above_le (h : FallsAndRises F U W L m) (θ : ℝ) :
    ∑ i, meanChange (fun x => max (F x) θ) i ≤ 2 * (Ω.law.pr (θ < F ·) * L) := by
  simp only [meanChange_eq_two_mul_fall, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  calc ∑ i, exRedraw i (fun x x' => max (max (F x) θ - max (F x') θ) 0)
      ≤ ∑ i, exRedraw i fun x _ => if θ < F x then U x i else 0 := by
        refine sum_le_sum fun i _ => exRedraw_mono i fun x v => ?_
        have fall := (h.fall _ _).trans (changedWeight_update_le (h.fallWeights.nonneg x) x i v)
        split_ifs with above
        · rw [max_eq_left above.le]
          exact max_le (by linarith [le_max_left (F (Function.update x i v)) θ]) (h.fallWeights.nonneg x i)
        · simp [not_lt.1 above]
    _ ≤ Ω.law.ex fun x => if θ < F x then L else 0 := by
        simp only [exRedraw_left, ← Law.ex_sum]
        exact Law.ex_mono _ fun x => by split_ifs; exacts [h.fallWeights.sum_le x, by simp]
    _ = _ := by rw [Law.ex_ite, mul_zero, add_zero]

/-- One step of length `2 τ` up the tail. -/
theorem tail_step (h : FallsAndRises F U W L m) (hθ : m ≤ θ) (hτ : 0 < τ) (hξ : 0 ≤ ξ)
    (light : ∀ i, expectedWeight W i ≤ ξ) :
    (θ - m) * Ω.law.pr (θ + 2 * τ < F ·) ≤ 16 * L ^ 2 * ξ / τ ^ 2 * Ω.law.pr (θ < F ·) := by
  have hL := h.pos
  have markov : Ω.law.pr (θ + 2 * τ < F ·) ≤ Ω.law.ex (fun x => max (F x - τ) θ - θ) / τ :=
    (Law.pr_mono _ fun x hx => by linarith [le_max_left (F x - τ) θ]).trans
      (Law.pr_ge_le _ (fun x => sub_nonneg.2 (le_max_right (F x - τ) θ)) hτ)
  calc (θ - m) * Ω.law.pr (θ + 2 * τ < F ·)
      ≤ (θ - m) * Ω.law.ex (fun x => max (F x - τ) θ - θ) / τ := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left markov (sub_nonneg.2 hθ)
    _ ≤ 8 * L / τ * ξ * (2 * (Ω.law.pr (θ < F ·) * L)) / τ :=
        div_le_div_of_nonneg_right ((h.levels_above hθ hτ light (φ := id) fun _ _ _ => id).trans
          (mul_le_mul_of_nonneg_left (h.changes_above_le θ) (by positivity))) hτ.le
    _ = _ := by field_simp; ring

/-- Step 1 of Proposition 7.3: between `m + ε / 2` and `m + ε` the tail halves `k` times. -/
theorem upper_tail (h : FallsAndRises F U W L m) (hε : 0 < ε) (hk : 1 ≤ k)
    (light : ∀ i, expectedWeight W i ≤ ε ^ 3 / (2 ^ 10 * k ^ 2 * L ^ 2)) : Ω.law.pr (m + ε < F ·) ≤ 1 / 2 ^ k := by
  have hL := h.pos
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 hk
  obtain ⟨τ, hτ, rfl⟩ : ∃ τ, 0 < τ ∧ ε = 4 * k * τ := ⟨ε / (4 * k), by positivity, by field_simp⟩
  have halves (j : ℕ) : Ω.law.pr (m + 2 * (k + j) * τ < F ·) ≤ 1 / 2 ^ j := by
    induction j with
    | zero => simpa using Law.pr_le_one _ _
    | succ j ih =>
      have step := h.tail_step (θ := m + 2 * (k + j) * τ) (le_add_of_nonneg_right (by positivity)) hτ (by positivity) light
      rw [show m + 2 * (k + j) * τ + 2 * τ = m + 2 * (k + (j + 1 : ℕ)) * τ by push_cast; ring,
        show 16 * L ^ 2 * ((4 * k * τ) ^ 3 / (2 ^ 10 * k ^ 2 * L ^ 2)) / τ ^ 2 = k * τ by field_simp; ring] at step
      have spare := mul_nonneg (by positivity : 0 ≤ j * τ) (Law.pr_nonneg Ω.law (m + 2 * (k + (j + 1 : ℕ)) * τ < F ·))
      rw [pow_succ, ← div_div]
      refine le_of_mul_le_mul_left ?_ (mul_pos hk hτ)
      linarith [mul_le_mul_of_nonneg_left ih (mul_pos hk hτ).le]
  exact (Law.pr_mono _ fun x hx => by linarith).trans (halves k)

end FallsAndRises

/-- **Theorem 6.1(b).** -/
theorem thin_tails : ThinTails := fun _ _ _ _ _ _ _ hL h hε hk light median =>
  two_tails 0 ((h.fallsAndRises hL median).upper_tail hε hk light)
    (((h.const_sub 0).fallsAndRises hL (median.const_sub 0)).upper_tail hε hk light)

/-- Step 2 of Proposition 7.3. If the weights bound only squared changes of `f`, they still bound the changes of an upper
envelope of `(f - m)₊² / 2`. -/
theorem exists_envelope (hL : 0 < L) (h : AreWeights W L) (squares : ∀ x z, (f z - f x) ^ 2 ≤ changedWeight (W x) x z)
    (median : IsMedian f m) : ∃ F U, FallsAndRises F U W L 0 ∧ ∀ z, max (f z - m) 0 ^ 2 / 2 ≤ F z := by
  let value (z x : Ω) := max (f x - m) 0 ^ 2 / 2 - changedWeight (W x) x z
  choose best _ le_best using fun z => exists_max_image univ (value z) ⟨z, mem_univ z⟩
  refine ⟨fun z => value z (best z), fun z => W (best z),
    ⟨hL, ⟨fun z => h.nonneg _, fun z => h.sum_le _⟩, fun z z' => ?_, h.nonneg, ?_⟩, fun z => ?_⟩
  · have := le_best z' (best z) (mem_univ _)
    simp only [value] at this ⊢
    linarith [changedWeight_triangle (h.nonneg (best z)) (best z) z z']
  · refine median.below.trans (Law.pr_mono _ fun y low z => ?_)
    have gap : max (f (best z) - m) 0 ^ 2 ≤ |f (best z) - f y| ^ 2 :=
      pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith [le_abs_self (f (best z) - f y)]) (abs_nonneg _)) 2
    simp only [value, sq_abs] at gap ⊢
    linarith [squares (best z) z, squares y z, sq_nonneg (f (best z) + f y - 2 * f z)]
  · exact le_trans (by simp [value, changedWeight]) (le_best z z (mem_univ z))

/-- **Proposition 7.3 for `b = 2`.** -/
theorem thin_tails_from_squares : ThinTailsFromSquares := by
  intro Ω f W L ε m k hL h squares hε hk light median
  have upper {f : Ω → ℝ} {m : ℝ} (squares : ∀ x z, (f z - f x) ^ 2 ≤ changedWeight (W x) x z) (median : IsMedian f m) :
      Ω.law.pr (fun x => m + ε < f x) ≤ 1 / 2 ^ k := by
    obtain ⟨F, U, setting, le_F⟩ := exists_envelope hL h squares median
    refine le_trans (Law.pr_mono _ fun x hx => ?_)
      (setting.upper_tail (ε := ε ^ 2 / 2) (by positivity) hk fun i => (light i).trans_eq (by ring))
    have : ε < max (f x - m) 0 := lt_max_of_lt_left (by linarith)
    nlinarith [le_F x]
  exact two_tails 0 (upper squares median) (upper (fun x z => by linarith [squares x z]) (median.const_sub 0))

end AaronsonAmbainis
