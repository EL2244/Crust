import SatTimeSpace.FullExponent.Improvements
import SatTimeSpace.FullExponent.Conditions
import SatTimeSpace.Loop.BestExponents
/-!
# The improvements reach a fast speedup (Section 10.3)

If no speedup had ν < 1/c, there would be best exponents β and γ for batches and complementation. For
c < c*, one of them could still be improved.
-/
namespace SatTimeSpace.Improvements
open Filter Topology

/-- The infimum of the exponents of batch evaluation, and the supremum of those of
complementation. -/
abbrev BestExponents (batch complement : ℚ → Prop) (β γ : ℝ) : Prop :=
  Best (Rat.cast '' {b | 0 ≤ b ∧ batch b}) (Rat.cast '' {g | 1 ≤ g ∧ complement g}) β γ

variable {c : ℚ} {speedup complement batch : ℚ → Prop} {joined : ℚ → ℚ → Prop} {β γ η : ℝ}
  (R : Improvements c speedup complement batch joined)
include R

/-- Without a fast speedup, Lemma 7.4 keeps β above 1/3, and so Lemma 7.3 keeps γ below 3. -/
theorem exists_bestExponents (hc : 1 < c) (c_le : c ≤ 2) (slow : ∀ ν, 0 ≤ ν → speedup ν → 1 ≤ c * ν) :
    ∃ β γ, BestExponents batch complement β γ ∧ 1 / 3 ≤ β ∧ 1 ≤ γ := by
  have c_pos : 0 < c := by linarith
  have third : ∀ b, 0 ≤ b → batch b → 1 ≤ 3 * b := fun b hb hB => by
    have := slow _ (by positivity) (R.speedup_of_batch hb hB)
    rw [← mul_div_assoc, one_le_div (by positivity)] at this
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ c_pos.le c_le 2) hb]
  have from_one := fun g hg => R.batch_of_speedup (γ := g) zero_le_one hg R.speedup_one
  refine exists_best (high := 3)
    ⟨1, ⟨zero_le_one, by simpa using from_one 1 le_rfl R.complement_one⟩, Rat.cast_one⟩
    ⟨1, ⟨le_rfl, R.complement_one⟩, Rat.cast_one⟩ ?_ ?_
  · rintro _ ⟨b, ⟨hb, hB⟩, rfl⟩
    have : (1 : ℝ) ≤ 3 * b := by exact_mod_cast third b hb hB
    linarith
  · rintro _ ⟨g, ⟨hg, hC⟩, rfl⟩
    have g_pos : 0 < g := by linarith
    have := third _ (by positivity) (from_one g hg hC)
    rw [mul_one_div, one_le_div g_pos] at this
    exact_mod_cast this

/-- Lemma 7.4 followed by Lemma 7.3 does not improve the best β. -/
theorem no_better_batch (best : BestExponents batch complement β γ) (hc : 1 < c) (hβ : 0 < β)
    (hγ : 0 < γ) : (1 + β) * γ ≤ c := by
  refine not_lt.1 fun large => ?_
  have near : ∀ᶠ p : ℝ × ℝ in 𝓝 (β, γ), c * p.1 / (1 + p.1) / p.2 < β :=
    ContinuousAt.eventually_lt (by fun_prop (disch := dsimp only; positivity)) continuousAt_const
      (by dsimp only; rw [div_div, div_lt_iff₀ (by positivity)]; nlinarith)
  obtain ⟨_, ⟨b, ⟨hb, hB⟩, rfl⟩, _, ⟨g, ⟨hg, hC⟩, rfl⟩, better⟩ := best.attained near
  have improved := R.batch_of_speedup (by positivity) hg (R.speedup_of_batch hb hB) hC
  exact not_le.2 better (best.inf.1 ⟨_, ⟨by positivity, improved⟩, by push_cast; rfl⟩)

/-- Proposition 8.5 does not improve the best γ, so its conditions do not hold strictly at η = γ. -/
theorem no_better_complement (best : BestExponents batch complement β γ) (hγ : 1 ≤ γ) (γ_lt : γ < 3)
    (enough : β * (γ - 1) < (c - 1) * γ) : ¬ (c - 1) * γ + (c - 1) * β * (γ - 1) < γ := by
  intro fast
  have near : ∀ᶠ η : ℝ in 𝓝 γ,
      η < 3 ∧ β * (η - 1) < (c - 1) * η ∧ (c - 1) * η + (c - 1) * β * (η - 1) < γ := by
    refine .and ?_ (.and ?_ ?_) <;> exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ‹_›
  obtain ⟨η, larger, η_lt, enough, fast⟩ := exists_rat_above near
  have near : ∀ᶠ p : ℝ × ℝ in 𝓝 (β, γ),
      p.1 * (η - 1) < (c - 1) * η ∧ (c - 1) * η + (c - 1) * p.1 * (η - 1) < p.2 := by
    refine .and ?_ ?_ <;> exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ‹_›
  obtain ⟨_, ⟨b, ⟨hb, hB⟩, rfl⟩, _, ⟨g, ⟨hg, hC⟩, rfl⟩, enough, fast⟩ := best.attained near
  dsimp only at enough fast
  have η_ge : 1 ≤ η := by exact_mod_cast hγ.trans larger.le
  have improved := R.complement_of_batch hb hg η_ge (by exact_mod_cast η_lt.le)
    (by exact_mod_cast enough.le) (by exact_mod_cast fast.le) hB hC
  exact not_le.2 larger (best.sup.1 ⟨η, ⟨η_ge, improved⟩, rfl⟩)

/-- Lemma 7.4 followed by Proposition 10.3 multiplies β by η* / η₀, where η* = c² / ((1 + β) γ). It
does not improve the best β, so (10.1) and (10.2) do not hold strictly at η*. -/
theorem no_faster_batch (best : BestExponents batch complement β γ) (hc : 1 < c) (hβ : 0 < β)
    (hγ : 0 < γ) (γ_lt : γ < c) (low : c ≤ η) (high : η < 3) (star : η * ((1 + β) * γ) = c ^ 2) :
    ¬ ((c - 1) * η + (c - 1) * β * (η - 1) < (1 + γ) * η / c ∧ β * (η - 1) < (c - 1) * η - η / c) := by
  intro ⟨fast, enough⟩
  have near : ∀ᶠ η : ℝ in 𝓝 η, η < 3 ∧
      (c - 1) * η + (c - 1) * β * (η - 1) < (1 + γ) * η / c ∧ β * (η - 1) < (c - 1) * η - η / c := by
    refine .and ?_ (.and ?_ ?_) <;> exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ‹_›
  obtain ⟨η₀, larger, high, fast, enough⟩ := exists_rat_above near
  have η₀_ge : c ≤ η₀ := by exact_mod_cast low.trans larger.le
  have η₀_pos : 0 < η₀ := by linarith
  have better : c * β / (1 + β) * (c / γ) / η₀ < β := by
    rw [div_lt_iff₀ (by exact_mod_cast η₀_pos), div_mul_div_comm, div_lt_iff₀ (by positivity)]
    linarith [congrArg (β * ·) star, mul_lt_mul_of_pos_left larger (by positivity : 0 < β * (1 + β) * γ)]
  have near : ∀ᶠ p : ℝ × ℝ in 𝓝 (β, γ), p.2 < c ∧
      (c - 1) * η₀ + (c - 1) * p.1 * (η₀ - 1) < (1 + p.2) * η₀ / c ∧
      p.1 * (η₀ - 1) < (c - 1) * η₀ - η₀ / c ∧ c * p.1 / (1 + p.1) * (c / p.2) / η₀ < β := by
    refine .and ?_ (.and ?_ (.and ?_ ?_)) <;>
      exact ContinuousAt.eventually_lt (by fun_prop (disch := dsimp only; positivity)) (by fun_prop) ‹_›
  obtain ⟨_, ⟨b, ⟨hb, hB⟩, rfl⟩, _, ⟨g, ⟨hg, hC⟩, rfl⟩, g_lt, fast, enough, better⟩ := best.attained near
  dsimp only at g_lt fast enough better
  have improved := R.faster_batches hc (by positivity) hb hg (by exact_mod_cast g_lt.le) η₀_ge
    (by exact_mod_cast high.le) (by exact_mod_cast fast) (by exact_mod_cast enough.le)
    (R.speedup_of_batch hb hB) hB hC
  exact not_le.2 better (best.inf.1 ⟨_, ⟨by positivity, improved⟩, by push_cast; rfl⟩)

/-- **For 1.9 ≤ c < c*, the improvements reach a speedup with ν < 1/c.** -/
theorem reach_fast_speedup (large : (1.9 : ℝ) ≤ c) (below : c < cStar) :
    ∃ ν, 0 ≤ ν ∧ c * ν < 1 ∧ speedup ν := by
  by_contra never
  have hc : 1 < c := by exact_mod_cast (by linarith : (1 : ℝ) < c)
  have c_lt : (c : ℝ) < 2 := by linarith [value_cStar.2]
  obtain ⟨β, γ, best, hβ, hγ⟩ := R.exists_bestExponents hc (by exact_mod_cast c_lt.le)
    fun ν nonneg hS => not_lt.1 fun fast => never ⟨ν, nonneg, fast, hS⟩
  have β_pos : 0 < β := by linarith
  have γ_pos : 0 < γ := by linarith
  have product : β ≤ β * γ := le_mul_of_one_le_right β_pos.le hγ
  -- Step 1.
  have step_one : (1 + β) * γ ≤ c := R.no_better_batch best hc β_pos γ_pos
  rcases le_total ((c - 1 : ℝ) ^ 2 * γ) 1 with small | big
  · -- Step 2: if γ ≤ 1/d², then hiding the input improves the complementation.
    exact R.no_better_complement best hγ (by linarith)
      (by linarith [mul_le_mul_of_nonneg_right large γ_pos.le])
      (Conditions.can_raise large below hγ step_one small)
  · -- Step 3: if γ ≥ 1/d², then hiding the lists improves the batches.
    obtain ⟨η, η_pos, star⟩ : ∃ η : ℝ, 0 < η ∧ η * ((1 + β) * γ) = c ^ 2 :=
      ⟨c ^ 2 / ((1 + β) * γ), div_pos (pow_pos (by linarith) 2) (by positivity),
        div_mul_cancel₀ _ (by positivity)⟩
    have low : c ≤ η := le_of_mul_le_mul_right
      (by linarith [mul_le_mul_of_nonneg_left step_one η_pos.le]) (by linarith : (0 : ℝ) < c)
    have high : η < 3 := by
      linarith [mul_le_mul_of_nonneg_left (by linarith : 4 / 3 ≤ (1 + β) * γ) η_pos.le,
        mul_lt_mul_of_pos_left c_lt (by linarith : (0 : ℝ) < c)]
    exact R.no_faster_batch best hc β_pos γ_pos (by linarith) low high star
      (Conditions.can_descend large below β_pos.le hγ η_pos step_one big star)

end SatTimeSpace.Improvements
