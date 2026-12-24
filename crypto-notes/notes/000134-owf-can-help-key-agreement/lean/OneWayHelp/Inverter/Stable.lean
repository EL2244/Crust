import OneWayHelp.Inverter.Replace
import Shared.Probability.Distance

/-!
# The inverter gives nothing away

Lemma 10.2 of the paper. When the challenger's two keys are put into the oracle, the answer to any query, refusal
included, changes with probability `O(2^-κ)`. The hat keeps its size, few of the old tickets are lost, and the new
tickets are almost never drawn.
-/

noncomputable section
namespace OneWayHelp
variable {ι T : Type} [Fintype T]

/-- Two hats of sizes `g²` and `g'²` have `c` tickets in common, and the second has `n` more. -/
theorem two_hats {g g' c n : ℝ} (hg : 0 < g) (hg' : 0 ≤ g') (hc : 0 ≤ c) (hn : 0 ≤ n) (first : c ≤ g ^ 2)
    (second : c + n ≤ g' ^ 2) :
    |c / g ^ 2 - c / g' ^ 2| + n / g' ^ 2 ≤ 4 * |g' / g - 1| + min (g ^ 2) n / g ^ 2 := by
  have scale {z : ℝ} (h0 : 0 ≤ z) (h : z ≤ g' ^ 2) : z / g ^ 2 = z / g' ^ 2 * (g' / g) ^ 2 := by
    rcases hg'.eq_or_lt with rfl | pos
    · simp [le_antisymm (by simpa using h) h0]
    · field_simp
  have x0 : 0 ≤ c / g' ^ 2 := by positivity
  have y0 : 0 ≤ n / g' ^ 2 := by positivity
  have ρ0 : 0 ≤ g' / g := by positivity
  have x1 : c / g' ^ 2 ≤ 1 := div_le_one_of_le₀ (by linarith) (sq_nonneg _)
  have y1 : n / g' ^ 2 ≤ 1 := div_le_one_of_le₀ (by linarith) (sq_nonneg _)
  have x2 : c / g ^ 2 ≤ 1 := div_le_one_of_le₀ first (sq_nonneg _)
  rw [← min_div_div_right (sq_nonneg g), div_self (pow_pos hg 2).ne', scale hn (by linarith)]
  rw [scale hc (by linarith)] at x2 ⊢
  generalize c / g' ^ 2 = x, n / g' ^ 2 = y, g' / g = ρ at x0 y0 ρ0 x1 y1 x2 ⊢
  have common : |x * ρ ^ 2 - x| ≤ 2 * |ρ - 1| := by
    rw [show x * ρ ^ 2 - x = x * (ρ + 1) * (ρ - 1) by ring, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg x0 (sq_nonneg (ρ - 1))]) (abs_nonneg _)
  have new : y - 2 * |ρ - 1| ≤ min 1 (y * ρ ^ 2) := le_min (by linarith [abs_nonneg (ρ - 1)]) <| by
    nlinarith [mul_nonneg y0 (sq_nonneg (ρ - 1)), mul_le_mul_of_nonneg_left (neg_le_abs (ρ - 1)) y0,
      mul_le_mul_of_nonneg_right y1 (abs_nonneg (ρ - 1))]
  linarith

/-- The distance between draws from two hats has three parts: the change in size, the lost tickets and the new tickets.
This is Step 3 in the proof of Lemma 10.2. -/
theorem Tickets.statDist_draw_le {R : ι → Type} (Q : Tickets R T) {P P' : T → Prop} {H H' : ℝ} (h : Q.total P ≤ H)
    (h' : Q.total P' ≤ H') :
    statDist (Q.draw P H h) (Q.draw P' H' h') ≤
      |(Q.total fun t => P' t ∧ P t) / H - (Q.total fun t => P' t ∧ P t) / H'| +
        (Q.total fun t => P' t ∧ ¬P t) / H' + (Q.total fun t => P t ∧ ¬P' t) / H := by
  classical
  have hH := (Q.total_nonneg P).trans h
  have hH' := (Q.total_nonneg P').trans h'
  let d (t : T) : ℝ := (if P t then Q.weight t else 0) / H - (if P' t then Q.weight t else 0) / H'
  have blank : |1 - Q.total P / H - (1 - Q.total P' / H')| ≤ ∑ t, |d t| := by
    refine le_of_eq_of_le ?_ (Finset.abs_sum_le_sum_abs d _)
    rw [abs_sub_comm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, sub_sub_sub_cancel_left]
    rfl
  calc _ ≤ ∑ t, |d t| := by
        rw [statDist_eq_half_sum, Fintype.sum_option]
        simp only [draw, Law.mass_ofMass, Option.elim]
        linarith
    _ = _ := by
      rw [div_eq_mul_inv, div_eq_mul_inv _ H', ← mul_sub, abs_mul, abs_of_nonneg (Q.total_nonneg _)]
      simp only [total, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      have w := abs_of_nonneg (Q.weight_nonneg t)
      by_cases p : P t <;> by_cases p' : P' t <;>
        simp [d, p, p', div_eq_mul_inv, ← mul_sub, abs_mul, w, abs_of_nonneg hH, abs_of_nonneg hH']

variable {κ : ι → Param} [DecidableEq ι]

/-- **Lemma 10.2.** -/
theorem invert_stable (Q : Tickets (fun σ => Record (κ σ)) T) (D : Sessions κ) (σ : ι) (act : Action (κ σ))
    (fresh : (D σ).Lacks act.1) :
    (unif (Outcome (κ σ))).ex (fun o => statDist (invert Q D) (invert Q (Function.update D σ ((D σ).replace act o)))) ≤
      200 / 2 ^ (κ σ).val := by
  -- The values of the paper's states `Z⁰`, `Z¹` and `Z⁺`.
  let μ := unif (Outcome (κ σ))
  let g₀ := D.rules.value Q D.state
  let g₁ o := (D.replace act o).rules.value Q (D.replace act o).state
  let g₂ o := D.rules.value Q (State.add D.state σ (D.rules.new σ act o))
  let η : ℝ := 1 / 2 ^ (κ σ).val
  have η0 : 0 < η := D.rules.price_pos σ
  have η1 : η ≤ 1 / 2 := D.rules.price_le σ
  have h02 (o) : g₀ ≤ g₂ o := D.rules.value_mono Q (State.subset_add _ _ _)
  have h12 (o) : g₁ o ≤ g₂ o := (D.replace_within act o fresh).value_le Q
  have h1 (o) : 0 ≤ g₁ o := Rules.value_nonneg ..
  have up : (1 - η) * μ.ex g₂ ≤ g₀ := (D.rules.value_isBound Q).act D.state σ act
  have down : (1 - η / 2) * g₀ ≤ μ.ex g₁ := Rules.le_ex_value Q μ (D.within_replace act) pr_touched (by linarith)
  let lost o := Q.total fun t => Q.Valid D.state t ∧ ¬Q.Valid (D.replace act o).state t
  have distance (o) : statDist (invert Q D) (invert Q (D.replace act o)) ≤
      |_ / g₀ ^ 2 - _ / g₁ o ^ 2| + _ / g₁ o ^ 2 + lost o / g₀ ^ 2 :=
    Q.statDist_draw_le (count_le_hat Q D) (count_le_hat Q (D.replace act o))
  rw [show (200 : ℝ) / 2 ^ (κ σ).val = 200 * η from div_eq_mul_one_div ..]
  rcases (show 0 ≤ g₀ from Rules.value_nonneg ..).eq_or_lt with zero | pos
  · -- A worthless query stays worthless, and is always refused.
    have mean : μ.ex g₂ = 0 := le_antisymm (by nlinarith) (μ.ex_nonneg _ fun o => (h1 o).trans (h12 o))
    refine μ.ex_le_const fun o => (distance o).trans ?_
    have : g₁ o = 0 := le_antisymm
      ((h12 o).trans_eq ((μ.ex_eq_zero_iff fun o => (h1 o).trans (h12 o)).1 mean o (mem_support_unif o))) (h1 o)
    simpa [this, ← zero] using η0.le
  have pointwise (o) : statDist (invert Q D) (invert Q (D.replace act o)) ≤
      4 * ((2 * g₂ o - g₀ - g₁ o) / g₀) + D.rules.added Q D.state act o / g₀ ^ 2 + lost o / g₀ ^ 2 := by
    refine (distance o).trans (add_le_add ((two_hats pos (h1 o) (Q.total_nonneg _) (Q.total_nonneg _)
      ((Q.total_mono fun _ h => h.2).trans (count_le_hat Q D))
      ((Q.total_split _ _).ge.trans (count_le_hat Q (D.replace act o)))).trans (add_le_add ?_ ?_)) le_rfl)
    · rw [div_sub_one pos.ne', abs_div, abs_of_pos pos]
      gcongr
      exact abs_le.2 ⟨by linarith [h02 o], by linarith [h12 o]⟩
    · refine div_le_div_of_nonneg_right (min_le_min le_rfl (Q.total_mono fun t h => ⟨fun τ => ?_, h.2⟩)) (sq_nonneg _)
      rw [State.add_apply]
      exact (D.replace_within act o fresh).state τ (h.1 τ)
  have size : (2 * μ.ex g₂ - g₀ - μ.ex g₁) / g₀ ≤ 5 * η := by
    have : μ.ex g₂ ≤ 2 * g₀ := by nlinarith [μ.const_le_ex h02]
    rw [div_le_iff₀ pos]
    nlinarith
  have new : μ.ex (D.rules.added Q D.state act) / g₀ ^ 2 ≤ 72 * η := by
    have half : (2 ^ ((κ σ).val - 1) : ℕ) * η = 1 / 2 := by
      simp only [η, Nat.cast_pow, Nat.cast_ofNat]
      rw [← pow_sub_one_mul (NeZero.ne (κ σ).val) (2 : ℝ)]
      field_simp
    have := mul_le_mul_of_nonneg_left (D.rules.ex_added_le Q D.state act (β := η / 2)
      (fun c => (μ.pr_mono fun o h => SessionData.new_subset_touched h).trans (pr_touched c))
      (by positivity) pos half.le (by linarith)) η0.le
    rw [← mul_assoc, mul_comm η, half] at this
    rw [div_le_iff₀ (by positivity)]
    linarith
  have old : μ.ex lost / g₀ ^ 2 ≤ η / 2 := by
    rw [div_le_iff₀ (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (count_le_hat Q D) (by positivity))
    rw [Q.ex_total μ fun o t => Q.Valid D.state t ∧ ¬Q.Valid (D.replace act o).state t, Tickets.count, Tickets.total,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases h : Q.Valid D.state t
    · rw [ite_eq_left h]
      refine mul_le_mul_of_nonneg_right ((μ.pr_mono fun o ho => ?_).trans (pr_touched (Q.record t σ)))
        (Q.weight_nonneg t)
      by_contra untouched
      exact ho.2 fun τ => Or.resolve_right ((D.within_replace act o).state τ (h τ))
        fun h => untouched (State.mem_of_mem_only (c := Q.record t) h)
    · simp [h]
  refine (μ.ex_mono pointwise).trans ?_
  simp only [Law.ex_add, Law.ex_const_mul, Law.ex_div_const, Law.ex_sub, Law.ex_const]
  linarith

end OneWayHelp
