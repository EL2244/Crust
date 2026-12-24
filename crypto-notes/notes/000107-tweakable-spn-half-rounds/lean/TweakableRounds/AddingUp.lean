import TweakableRounds.Sampling
import TweakableRounds.Patterns
import TweakableRounds.Extraction
import TweakableRounds.AddingUp.Transfer

/-!
# Adding up (Section 10)

The ratio falls short of 1 by at most the probability that the procedure fails (Section 6). In the backward phase that
probability comes from colliding walks and bad queries, and each of these contains a pattern (Section 9). A pattern occurs there
about as rarely as it does for random functions (Section 7), and for random functions all patterns together have probability
O(r q (4ε)ʳ) (Section 8).
-/

noncomputable section
namespace TweakableRounds
open Finset Setting

variable {τ : Setting}

namespace Outcome

/-- **Lemma 10.1,** first part, with 24/7 in place of 4: the expected error of a query is bounded by the patterns for it. -/
theorem meanError_le (o : Outcome τ) {k : ℕ} (hk : k < τ.q) :
    o.meanError k ≤ ∑ P ∈ τ.patterns with P.j = o.order k, 24 / 7 * P.chance o.T o.S := by
  refine le_trans ?_ (sum_le_sum fun P hP => (mem_patterns.1 (mem_filter.1 hP).1).mean_occurrence_le o hk.le)
  rw [← mean_sum]
  refine mean_mono hk.le fun h valid done => ?_
  rw [← sum_div]
  split_ifs with bad
  · exact div_nonneg (sum_nonneg fun _ _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _) (pow_pos τ.one_sub_ε_pos _).le
  refine div_le_div_of_nonneg_right (le_trans (τ.restarts.ex_mono fun ω => ?_) (Law.ex_sum _ _ _).le) (pow_pos τ.one_sub_ε_pos _).le
  refine le_trans (h.fill.pr_mono_support fun S hS ⟨_, walk⟩ => ?_) (Law.pr_exists_mem_le _ _ _)
  obtain ⟨P, hP, query, occurs⟩ := walk.exists_pattern (next_order valid hk (done bad)) bad (History.allows_of_mem_fill hS)
  exact ⟨P, mem_filter.2 ⟨mem_patterns.2 hP, query⟩, occurs⟩

/-- **Lemma 10.1,** second part: the probability of a bad query is bounded by the patterns. The paper sums only over those
with `I = ∅`. -/
theorem badChance_le (o : Outcome τ) : o.badChance ≤ ∑ P ∈ τ.patterns, 24 / 7 * P.chance o.T o.S := by
  refine le_trans ?_ (sum_le_sum fun P hP => (mem_patterns.1 hP).mean_occurrence_le o le_rfl)
  rw [← mean_sum]
  refine mean_mono le_rfl fun h valid _ => ?_
  rw [← sum_div, le_div_iff₀ (pow_pos τ.one_sub_ε_pos _)]
  split_ifs with bad
  swap
  · exact (zero_mul _).trans_le (sum_nonneg fun _ _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _)
  rw [one_mul]
  refine (pow_le_one₀ τ.one_sub_ε_pos.le (sub_le_self _ τ.ε_nonneg)).trans
    (le_trans (τ.restarts.const_le_ex fun ω => ?_) (Law.ex_sum _ _ _).le)
  refine le_trans (Law.pr_eq_one_iff.2 fun S hS => ?_).ge (Law.pr_exists_mem_le _ _ _)
  obtain ⟨P, hP, occurs⟩ := bad.exists_pattern valid (History.allows_of_mem_fill hS) ω
  exact ⟨P, mem_patterns.2 hP, occurs⟩

/-- The ratio, given an outcome of the forward phase in which every query has stopped. -/
theorem ratio (o : Outcome τ) : (1 - 48 / 7 * ∑ P ∈ τ.patterns, P.chance o.T o.S) * τ.ideal univ ≤ o.start.success := by
  have errors : ∑ k ∈ range τ.q, o.meanError k ≤ ∑ P ∈ τ.patterns, 24 / 7 * P.chance o.T o.S := by
    have all : (range τ.q).image o.order = univ := eq_univ_of_card _ ((card_image_of_injOn order_injOn).trans (card_range _))
    rw [← sum_fiberwise τ.patterns (·.j), ← all, sum_image order_injOn]
    exact sum_le_sum fun k hk => o.meanError_le (mem_range.1 hk)
  have bad := o.badChance_le
  rw [← mul_sum] at errors bad
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (Law.pr_nonneg _ _)) o.le_success

end Outcome

/-- **Theorem 5.4,** given that the S-boxes contain the attacker's entries. -/
theorem Setting.Admits.ratio {layers : Law τ.Layers} (admits : τ.Admits layers) :
    (1 - 64 * τ.r * τ.q * (4 * τ.ε) ^ τ.r) * τ.ideal univ ≤ layers.ex fun T => τ.sboxes.pr fun S => ∀ ℓ, τ.Joins T S ℓ := by
  -- The number of queries that collide in every round of the forward phase.
  have forward : (layers.ex fun T => τ.sboxes.ex fun S => (#(τ.active T S τ.r) : ℝ)) ≤ τ.q * τ.ε ^ τ.r := by
    rw [Law.ex_comm]
    refine Law.ex_le_const _ fun S => ?_
    simpa [q] using (layers.ex_card_filter univ fun ℓ T => ℓ ∈ τ.active T S τ.r).trans_le
      (sum_le_sum fun ℓ _ => admits.pr_active_le S ℓ le_rfl)
  have backward := admits.sum_chance_le
  have unit : τ.q * τ.ε ^ τ.r ≤ τ.r * τ.q * (4 * τ.ε) ^ τ.r :=
    mul_le_mul (le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.2 τ.one_le_r))
      (pow_le_pow_left₀ τ.ε_nonneg (by linarith [τ.ε_nonneg]) _) (pow_nonneg τ.ε_nonneg _) (by positivity)
  calc _ ≤ layers.ex fun T => τ.sboxes.ex fun S =>
            (1 - #(τ.active T S τ.r) - 48 / 7 * ∑ P ∈ τ.patterns, P.chance T S) * τ.ideal univ := by
        simp only [Law.ex_mul_const, Law.ex_sub, Law.ex_const, Law.ex_const_mul, Law.ex_sum]
        refine mul_le_mul_of_nonneg_right ?_ (Law.pr_nonneg _ _)
        linarith [mul_nonneg (Nat.cast_nonneg τ.q) (pow_nonneg τ.ε_nonneg τ.r)]
    _ ≤ layers.ex fun T => τ.sboxes.ex fun S => (τ.fill (fun i => τ.used T S (τ.active T S i) i) S).pr (∀ ℓ, τ.Joins T · ℓ) := by
        refine layers.ex_mono fun T => τ.sboxes.ex_mono_support fun S hS => ?_
        rcases (τ.active T S τ.r).eq_empty_or_nonempty with stopped | running
        · have ratio := Outcome.ratio ⟨T, S, agree_of_mem_fill hS, stopped⟩
          rw [History.success, History.fill, funext History.start_known] at ratio
          rwa [stopped, card_empty, Nat.cast_zero, sub_zero]
        · have : 0 ≤ ∑ P ∈ τ.patterns, P.chance T S := sum_nonneg fun _ _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _
          have one := Nat.one_le_cast (α := ℝ).2 running.card_pos
          exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Law.pr_nonneg _ _)).trans (Law.pr_nonneg _ _)
    _ = _ := layers.ex_congr fun T => ex_fill_forward T _

end TweakableRounds
