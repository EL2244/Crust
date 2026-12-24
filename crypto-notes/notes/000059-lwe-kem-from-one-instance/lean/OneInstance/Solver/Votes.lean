import OneInstance.Statements
import OneInstance.Solver.Trials
import Shared.Probability.Concentration.Binomial

/-!
# Rare events are cheap to count (Section 2.4 and Lemma 6.2)

Two probabilities `a₁` and `a₀` can be told apart in about `1 / (√a₁ - √a₀)²` trials, however small they are. So a vote
rarely keeps a candidate whose rate has a square root well below that of another.
-/

noncomputable section
namespace OneInstance

/-- **Lemma 6.2 (comparing two counts).** The proof is Markov's inequality for `z ^ (N₁ - N₀)`, with `z = √(a₀ / a₁)`. -/
theorem comparing_counts : ComparingCounts := by
  intro R a₁ a₀ nonneg less le_one
  have pos : 0 < a₁ := nonneg.trans_lt less
  have root_pos : 0 < √a₁ := Real.sqrt_pos.2 pos
  obtain ⟨z, hz⟩ : ∃ z, z = √a₀ / √a₁ := ⟨_, rfl⟩
  have z_nonneg : 0 ≤ z := hz ▸ div_nonneg (Real.sqrt_nonneg _) root_pos.le
  have z_le_one : z ≤ 1 := hz ▸ (div_le_one root_pos).2 (Real.sqrt_le_sqrt less.le)
  have mean₁ : a₁ * z = √a₁ * √a₀ := by rw [hz, ← mul_div_assoc, mul_div_right_comm, Real.div_sqrt]
  have mean₀ : a₀ * z⁻¹ = √a₁ * √a₀ := by rw [hz, inv_div, ← mul_div_assoc, mul_div_right_comm, Real.div_sqrt, mul_comm]
  have moment {a w : ℝ} (a_nonneg : 0 ≤ a) (a_le_one : a ≤ 1) (w_nonneg : 0 ≤ w) :
      ((binomial R a).ex fun N => w ^ N) ≤ Real.exp (R * (a * w - a)) := by
    rw [ex_binomial_pow a_nonneg a_le_one, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith [mul_nonneg a_nonneg w_nonneg]) (by linarith [Real.add_one_le_exp (a * w - a)]) R
  calc ((binomial R a₁).prod (binomial R a₀)).pr fun N => N.1 ≤ N.2
    _ ≤ ((binomial R a₁).prod (binomial R a₀)).ex fun N => z ^ N.1 * z⁻¹ ^ N.2 := by
      rw [Law.pr_eq]
      refine Law.ex_mono_support _ fun N possible => ?_
      split_ifs with behind
      · obtain rfl | positive := nonneg.eq_or_lt
        · have never : N.2 = 0 := by_contra fun sometimes =>
            Law.mem_support.1 (Law.mem_support_prod.1 possible).2 (by simp [mass_binomial le_rfl zero_le_one, sometimes])
          simp [never, show N.1 = 0 by omega]
        · have z_pos : 0 < z := hz ▸ div_pos (Real.sqrt_pos.2 positive) root_pos
          rw [inv_pow, ← div_eq_mul_inv, one_le_div (pow_pos z_pos _)]
          exact pow_le_pow_of_le_one z_nonneg z_le_one behind
      · positivity
    _ ≤ Real.exp (R * (a₁ * z - a₁)) * Real.exp (R * (a₀ * z⁻¹ - a₀)) := by
      rw [Law.ex_prod_mul _ _ (fun N : ℕ => z ^ N) fun N : ℕ => z⁻¹ ^ N]
      exact mul_le_mul (moment pos.le le_one z_nonneg) (moment nonneg (by linarith) (inv_nonneg.2 z_nonneg))
        (Law.ex_nonneg _ _ fun _ => by positivity) (Real.exp_pos _).le
    _ = Real.exp (-R * (√a₁ - √a₀) ^ 2) := by
      rw [← Real.exp_add, mean₁, mean₀, sub_sq, Real.sq_sqrt nonneg, Real.sq_sqrt pos.le]
      congr 1
      ring

variable {Y : Type} [Zero Y] {candidates : Finset Y}

/-- The winner is a candidate with the highest count. -/
theorem winner_has_most (count : candidates → ℕ) (someone : candidates) :
    ∃ y : candidates, winner count = y ∧ ∀ z, count z ≤ count y := by
  obtain ⟨y, best⟩ := Option.ne_none_iff_exists'.1 <|
    (List.argmax_eq_none (f := count)).not.2 (Finset.Nonempty.toList_ne_nil ⟨someone, Finset.mem_univ _⟩)
  exact ⟨y, by rw [winner, best]; rfl, fun z => List.le_of_mem_argmax (by simp) best⟩

/-- The counts in a vote are independent binomial variables. -/
theorem vote_eq (R : ℕ) (trial : Y → Law Bool) :
    vote R candidates trial = (Law.pi fun y : candidates => binomial R ((trial y).mass true)).map winner := by
  have counts (μ : Law Bool) : binomial R (μ.mass true) = (μ.iid (Fin R)).map acceptances := by
    have := μ.iid_map_count (Finset.univ : Finset (Fin R)) (· = true)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  simp only [counts]
  rw [Law.pi_map, Law.map_map, vote]

/-- **A vote keeps a good candidate.** Let one candidate have at most `k` rivals, and let the square root of its rate exceed
that of every bad candidate by more than `gap`. -/
theorem vote_succeeds (R : ℕ) {trial : Y → Law Bool} {good : Y → Prop} {best : Y} {k : ℕ} {gap : ℝ}
    (stands : best ∈ candidates) (few : candidates.card ≤ k + 1) (gap_nonneg : 0 ≤ gap)
    (leads : ∀ y ∈ candidates, ¬good y → √((trial y).mass true) + gap < √((trial best).mass true)) :
    1 - k * Real.exp (-R * gap ^ 2) ≤ (vote R candidates trial).pr good := by
  classical
  let counts := Law.pi fun y : candidates => binomial R ((trial y).mass true)
  let b : candidates := ⟨best, stands⟩
  -- One bad rival rarely catches up.
  have rival (y : candidates) (other : y ≠ b) : (counts.pr fun N => ¬good y ∧ N b ≤ N y) ≤ Real.exp (-R * gap ^ 2) := by
    by_cases bad : good y
    · exact (Law.pr_eq_zero _ fun _ h => h.1 bad).le.trans (Real.exp_pos _).le
    have lead := leads y y.2 bad
    calc _
      _ = ((binomial R ((trial best).mass true)).prod (binomial R ((trial y).mass true))).pr fun N => N.1 ≤ N.2 := by
        rw [Law.pr_pi_update _ b, Law.pr_prod']
        simp only [bad, not_false_eq_true, true_and, Function.update_self, Function.update_of_ne other]
        exact Law.ex_pi_apply (fun y : candidates => binomial R ((trial y).mass true)) y
          fun N₀ => (binomial R ((trial best).mass true)).pr (· ≤ N₀)
      _ ≤ Real.exp (-R * (√((trial best).mass true) - √((trial y).mass true)) ^ 2) :=
        comparing_counts R _ _ (Law.mass_nonneg _ _) ((Real.sqrt_lt_sqrt_iff (Law.mass_nonneg _ _)).1 (by linarith))
          (Law.mass_le_one _ _)
      _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ gap_nonneg (by linarith) 2) (by simp))
  have fails : ((vote R candidates trial).pr fun y => ¬good y) ≤ k * Real.exp (-R * gap ^ 2) := calc _
    _ ≤ counts.pr fun N => ∃ y ∈ Finset.univ.erase b, ¬good y ∧ N b ≤ N y := by
      rw [vote_eq, Law.pr_map]
      refine Law.pr_mono _ fun N bad => ?_
      obtain ⟨y, wins, most⟩ := winner_has_most N b
      rw [wins] at bad
      refine ⟨y, Finset.mem_erase.2 ⟨?_, Finset.mem_univ y⟩, bad, most b⟩
      rintro rfl
      linarith [leads best stands bad]
    _ ≤ (Finset.univ.erase b).card * Real.exp (-R * gap ^ 2) :=
      Law.pr_exists_mem_le_card_mul _ _ fun y other => rival y (Finset.ne_of_mem_erase other)
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (Real.exp_pos _).le
      rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_coe]
      omega
  linarith [(vote R candidates trial).pr_not good]

end OneInstance
