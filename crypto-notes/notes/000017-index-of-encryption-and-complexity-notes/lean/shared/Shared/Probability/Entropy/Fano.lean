import Shared.Probability.Entropy.Binary
import Shared.Probability.Entropy.Families
import Shared.Probability.Coupling

/-!
# Fano's inequality, and the continuity of entropy

Each bound here reveals whether an error has happened, which costs the binary entropy of its probability, and then
treats the two cases separately.
-/

noncomputable section

open Real

namespace Law

variable {Ω α β ι : Type*} (μ : Law Ω) (X : Ω → α) (Y : Ω → β) {ε : ℝ}

theorem condEntropy_given_indicator (E : Ω → Prop) [DecidablePred E] : (μ.condEntropy X fun ω => (Y ω, decide (E ω))) =
    μ.pr E * (μ.cond E).condEntropy X Y + (1 - μ.pr E) * (μ.cond fun ω => ¬E ω).condEntropy X Y := by
  rw [condEntropy_given_pair_eq_ex, ex_map, ← ex_ite]
  exact μ.ex_congr fun ω => by by_cases h : E ω <;> simp [h]
/-- Learning whether an event has happened lowers the entropy, on average. -/
theorem condEntropy_cond_add_cond_le (E : Ω → Prop) :
    μ.pr E * (μ.cond E).condEntropy X Y + (1 - μ.pr E) * (μ.cond fun ω => ¬E ω).condEntropy X Y ≤ μ.condEntropy X Y := by
  classical
  exact (μ.condEntropy_given_indicator X Y E).ge.trans (μ.condEntropy_given_pair_le_fst _ _ _)
/-- It lowers the entropy by at most the entropy of the event. -/
theorem condEntropy_le_cond_add_cond (E : Ω → Prop) : μ.condEntropy X Y ≤ binaryEntropy (μ.pr E) +
    μ.pr E * (μ.cond E).condEntropy X Y + (1 - μ.pr E) * (μ.cond fun ω => ¬E ω).condEntropy X Y := by
  classical
  have h := (μ.condMutualInfo_le_condEntropy_right X (fun ω => decide (E ω)) Y).trans (μ.condEntropy_le_entropy _ _)
  rw [condMutualInfo, condEntropy_given_pair_comm, condEntropy_given_indicator, entropy_indicator] at h
  linarith

private theorem pr_mul_condEntropy_le (E : Ω → Prop) (L : β → Finset α) {m : ℕ} (card : ∀ y, (L y).card ≤ m)
    (mem : ∀ ω, E ω → X ω ∈ L (Y ω)) : μ.pr E * (μ.cond E).condEntropy X Y ≤ μ.pr E * logb 2 m := by
  rcases (μ.pr_nonneg E).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  have mem (ω) (hω : ω ∈ (μ.cond E).support) := mem ω ((mem_support_cond h).1 hω).2
  refine mul_le_mul_of_nonneg_left ((condEntropy_le_ex_logb_card _ X Y L mem).trans ?_) h.le
  exact ex_le_const_support _ fun ω hω =>
    logb_two_le_logb_two (Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, mem ω hω⟩)) (Nat.cast_le.2 (card _))

/-! ## Fano's inequality -/

/-- Fano's inequality, for a guess `g Y` that is wrong with probability `ε`. -/
theorem fano [Fintype α] (g : β → α) (h : (μ.pr fun ω => g (Y ω) ≠ X ω) = ε) :
    μ.condEntropy X Y ≤ binaryEntropy ε + ε * logb 2 (Fintype.card α - 1 : ℕ) := by
  classical
  have wrong := pr_mul_condEntropy_le μ X Y (fun ω => g (Y ω) ≠ X ω) (fun y => Finset.univ.erase (g y))
    (m := Fintype.card α - 1) (fun y => by simp) fun ω e => by simpa using e.symm
  have right := pr_mul_condEntropy_le μ X Y (fun ω => ¬g (Y ω) ≠ X ω) (fun y => {g y}) (m := 1) (fun y => by simp)
    fun ω e => Finset.mem_singleton.2 (not_not.1 e).symm
  rw [pr_not, Nat.cast_one, logb_one] at right
  subst h
  linarith [μ.condEntropy_le_cond_add_cond X Y fun ω => g (Y ω) ≠ X ω]
/-- Fano's inequality, for a list of at most `m` guesses that misses with probability `ε`. -/
theorem fano_list [Fintype α] (L : β → Finset α) {m : ℕ} (card : ∀ y, (L y).card ≤ m)
    (h : (μ.pr fun ω => X ω ∉ L (Y ω)) = ε) :
    μ.condEntropy X Y ≤ binaryEntropy ε + ε * logb 2 (Fintype.card α) + (1 - ε) * logb 2 m := by
  have wrong := pr_mul_condEntropy_le μ X Y (fun ω => X ω ∉ L (Y ω)) (fun _ => Finset.univ) (m := Fintype.card α)
    (fun _ => le_rfl) fun _ _ => Finset.mem_univ _
  have right := pr_mul_condEntropy_le μ X Y (fun ω => ¬X ω ∉ L (Y ω)) L card fun _ => not_not.1
  rw [pr_not] at right
  subst h
  linarith [μ.condEntropy_le_cond_add_cond X Y fun ω => X ω ∉ L (Y ω)]

private theorem fano_card [Fintype α] (g : β → α) (h : (μ.pr fun ω => g (Y ω) ≠ X ω) ≤ ε) :
    μ.condEntropy X Y ≤ binaryEntropy (μ.pr fun ω => g (Y ω) ≠ X ω) + ε * logb 2 (Fintype.card α) := by
  have := μ.fano_list X Y (ε := μ.pr fun ω => g (Y ω) ≠ X ω) (fun y => {g y}) (m := 1) (fun y => by simp)
    (μ.pr_congr fun ω => by simp [@eq_comm _ (X ω)])
  rw [Nat.cast_one, logb_one] at this
  linarith [mul_le_mul_of_nonneg_right h (logb_two_natCast_nonneg (Fintype.card α))]

theorem fano_of_le [Fintype α] (g : β → α) (h : (μ.pr fun ω => g (Y ω) ≠ X ω) ≤ ε) (half : ε ≤ 1 / 2) :
    μ.condEntropy X Y ≤ binaryEntropy ε + ε * logb 2 (Fintype.card α) := by
  linarith [fano_card μ X Y g h, binaryEntropy_le_binaryEntropy (μ.pr_nonneg _) h half]
theorem fano_weak [Fintype α] (g : β → α) (h : (μ.pr fun ω => g (Y ω) ≠ X ω) ≤ ε) :
    μ.condEntropy X Y ≤ 1 + ε * logb 2 (Fintype.card α) := by
  linarith [fano_card μ X Y g h, binaryEntropy_le_one (μ.pr_nonneg fun ω => g (Y ω) ≠ X ω) (μ.pr_le_one _)]
theorem fano_bit [Fintype α] (two : Fintype.card α = 2) (g : β → α) :
    μ.condEntropy X Y ≤ binaryEntropy (μ.pr fun ω => g (Y ω) ≠ X ω) := by
  simpa [two] using μ.fano X Y g rfl
/-- If `Y` predicts the bits `X i` with mean error at most `ε ≤ 1/2`, their entropy given `Y` is at most `h(ε)` a bit. -/
theorem fano_bits [Fintype ι] [Nonempty ι] [Fintype α] (two : Fintype.card α = 2) (X : ι → Ω → α) (Y : Ω → β)
    (g : ι → β → α) (h : ((unif ι).ex fun i => μ.pr fun ω => g i (Y ω) ≠ X i ω) ≤ ε) (half : ε ≤ 1 / 2) :
    μ.condEntropy (fun ω i => X i ω) Y ≤ Fintype.card ι * binaryEntropy ε := by
  refine (μ.condEntropy_family_le_sum X Y).trans ?_
  rw [sum_eq_card_mul_ex_unif]
  refine mul_le_mul_of_nonneg_left ((ex_mono _ fun i => μ.fano_bit (X i) Y two (g i)).trans ?_) (Nat.cast_nonneg _)
  exact (ex_binaryEntropy_le _ (fun _ _ => μ.pr_nonneg _) fun _ _ => μ.pr_le_one _).trans
    (binaryEntropy_le_binaryEntropy (ex_nonneg _ _ fun _ => μ.pr_nonneg _) h half)

/-! ## Continuity -/

/-- Two pairs of variables that differ with probability `ε` have nearly the same conditional entropy. -/
theorem condEntropy_sub_le_of_pr_ne [Fintype α] (X' : Ω → α) (Y' : Ω → β)
    (h : (μ.pr fun ω => (X ω, Y ω) ≠ (X' ω, Y' ω)) = ε) :
    μ.condEntropy X Y - μ.condEntropy X' Y' ≤ binaryEntropy ε + ε * logb 2 (Fintype.card α) := by
  subst h
  generalize hE : (fun ω => (X ω, Y ω) ≠ (X' ω, Y' ω)) = E
  have same : (1 - μ.pr E) * (μ.cond fun ω => ¬E ω).condEntropy X Y =
      (1 - μ.pr E) * (μ.cond fun ω => ¬E ω).condEntropy X' Y' := by
    rw [← pr_not]
    rcases (μ.pr_nonneg fun ω => ¬E ω).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    have e := (μ.cond fun ω => ¬E ω).map_congr_support (f := fun ω => (X ω, Y ω)) (g := fun ω => (X' ω, Y' ω))
      fun ω hω => by subst hE; exact not_not.1 ((mem_support_cond h).1 hω).2
    exact congrArg (fun ν : Law (α × β) => (μ.pr fun ω => ¬E ω) * ν.condEntropy Prod.fst Prod.snd) e
  linarith [μ.condEntropy_le_cond_add_cond X Y E, μ.condEntropy_cond_add_cond_le X' Y' E,
    mul_le_mul_of_nonneg_left ((μ.cond E).condEntropy_le_logb_card X Y) (μ.pr_nonneg E),
    mul_nonneg (μ.pr_nonneg E) ((μ.cond E).condEntropy_nonneg X' Y')]
theorem condEntropy_sub_le_statDist [Fintype α] (μ ν : Law (α × β)) :
    μ.condEntropy Prod.fst Prod.snd - ν.condEntropy Prod.fst Prod.snd ≤
      binaryEntropy (statDist μ ν) + statDist μ ν * logb 2 (Fintype.card α) := by
  obtain ⟨ρ, ⟨rfl, rfl⟩, h⟩ := exists_optimal_coupling μ ν
  exact ρ.condEntropy_sub_le_of_pr_ne (·.1.1) (·.1.2) (·.2.1) (·.2.2) h

end Law

variable {Ω α β : Type*} [Fintype α] {ε : ℝ}

/-- Close laws give nearly the same conditional entropy, however many values the condition has. -/
theorem Close.abs_condEntropy_sub_le {μ ν : Law Ω} (h : Close ε μ ν) (half : ε ≤ 1 / 2) (X : Ω → α) (Y : Ω → β) :
    |μ.condEntropy X Y - ν.condEntropy X Y| ≤ binaryEntropy ε + ε * logb 2 (Fintype.card α) := by
  have one {μ ν : Law Ω} (h : Close ε μ ν) :
      μ.condEntropy X Y - ν.condEntropy X Y ≤ binaryEntropy ε + ε * logb 2 (Fintype.card α) :=
    have le := (h.map fun ω => (X ω, Y ω)).statDist_le
    (Law.condEntropy_sub_le_statDist (μ.map fun ω => (X ω, Y ω)) (ν.map fun ω => (X ω, Y ω))).trans (add_le_add
      (binaryEntropy_le_binaryEntropy (statDist_nonneg _ _) le half) (mul_le_mul_of_nonneg_right le (logb_two_natCast_nonneg _)))
  exact abs_sub_le_iff.2 ⟨one h, one h.symm⟩
theorem Close.abs_entropy_sub_le {μ ν : Law α} (h : Close ε μ ν) (half : ε ≤ 1 / 2) :
    |μ.entropy - ν.entropy| ≤ binaryEntropy ε + ε * logb 2 (Fintype.card α) := by
  simpa only [Law.condEntropy_const, Law.map_id] using h.abs_condEntropy_sub_le half (fun a => a) fun _ => ()
theorem Close.abs_mutualInfo_sub_le {μ ν : Law Ω} (h : Close ε μ ν) (half : ε ≤ 1 / 2) (X : Ω → α) (Y : Ω → β) :
    |μ.mutualInfo X Y - ν.mutualInfo X Y| ≤ 2 * (binaryEntropy ε + ε * logb 2 (Fintype.card α)) := by
  have plain := abs_le.1 ((h.map X).abs_entropy_sub_le half)
  have given := abs_le.1 (h.abs_condEntropy_sub_le half X Y)
  rw [Law.mutualInfo, Law.mutualInfo, abs_le]
  constructor <;> linarith [plain.1, plain.2, given.1, given.2]
