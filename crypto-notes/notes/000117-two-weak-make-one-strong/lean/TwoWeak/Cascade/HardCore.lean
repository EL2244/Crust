import TwoWeak.Cascade.Dense
import TwoWeak.Circuits.Repetition
import Shared.Probability.Duality.Minimax

/-!
# The hard-core lemma (Lemma 10.3)

If distinguishers tell `μ` from `ν` with advantage at most `ε`, then `μ` and `ν` have parts of density `1 - ε`, their *hard
cores*, that somewhat smaller distinguishers can hardly tell apart at all.

The proof is by the minimax theorem. One player picks a set of members of `μ` and a set of members of `ν`. The other picks a
test and two thresholds `α` and `β`. In the paper these are quantiles of the test. Here they are Lagrange multipliers, which
force the random sets of an optimal strategy to have density exactly `1 - ε`.
-/

noncomputable section
namespace TwoWeak.Cascade
variable {Name G : Type} {μ ν : Law G} {ε η δ : ℝ} {t : G → ℝ}

/-! ## The game, for any class of tests -/

/-- Even when an interval of its values is stretched to `[0, 1]`, the test `t` has an advantage of at most about `ε`. -/
def FoolsTruncations (ε η : ℝ) (μ ν : Law G) (t : G → ℝ) : Prop :=
  ∀ α β, 0 ≤ α → α ≤ β → β ≤ 1 → (μ.ex fun g => truncate α β (t g)) - (ν.ex fun g => truncate α β (t g)) ≤ ε * (β - α) + η

/-- The first player's loss, if she keeps a member `g` of `μ` with probability `a g` and one of `ν` with probability `b g`. -/
def loss (ε : ℝ) (μ ν : Law G) (a b t : G → ℝ) (α β : ℝ) : ℝ :=
  (μ.ex fun g => a g * (t g - β)) - (ν.ex fun g => b g * (t g - α)) + (1 - ε) * (β - α)

/-- Against one test, she keeps the members of `μ` that score at most `β` and the members of `ν` that score at least `α`. -/
theorem loss_le (nonneg : 0 ≤ ε) (le_one : ε ≤ 1) (range : ∀ g, t g ∈ Set.Icc 0 1) (fools : FoolsTruncations ε η μ ν t)
    (α β : ℝ) : loss ε μ ν (fun g => if t g ≤ β then 1 else 0) (fun g => if α ≤ t g then 1 else 0) t α β ≤ η := by
  -- The thresholds are moved into `[0, 1]`, and are merged if they are in the wrong order.
  let β' := truncate 0 1 β
  let α' := truncate 0 β' α
  have above : (μ.ex fun g => (if t g ≤ β then 1 else 0) * (t g - β)) ≤ μ.ex fun g => truncate α' β' (t g) - max β β' :=
    μ.ex_mono fun g => by have := Set.mem_Icc.1 (range g); simp only [α', β', truncate, boole_mul]; grind
  have below : (ν.ex fun g => truncate α' β' (t g) - min α α') ≤ ν.ex fun g => (if α ≤ t g then 1 else 0) * (t g - α) :=
    ν.ex_mono fun g => by have := Set.mem_Icc.1 (range g); simp only [α', β', truncate, boole_mul]; grind
  have stretched := fools α' β' (by simp [α', β', truncate]) (min_le_right _ _) (min_le_right _ _)
  have wider : β' - α' ≤ max β β' - min α α' := sub_le_sub (le_max_right _ _) (min_le_right _ _)
  have wider' : β - α ≤ max β β' - min α α' := sub_le_sub (le_max_left _ _) (min_le_left _ _)
  rw [Law.ex_sub, Law.ex_const] at above below
  rw [loss]
  linarith [mul_le_mul_of_nonneg_left wider nonneg, mul_le_mul_of_nonneg_left wider' (sub_nonneg.2 le_one)]

/-- By the minimax theorem, one random choice of the two sets works against all tests and thresholds. -/
theorem exists_forall_loss_le [Finite G] {𝒯 : (G → ℝ) → Prop} (nonneg : 0 ≤ ε) (le_one : ε ≤ 1)
    (range : ∀ t, 𝒯 t → ∀ g, t g ∈ Set.Icc 0 1) (fools : ∀ ω : Law (Subtype 𝒯), FoolsTruncations ε η μ ν fun g => ω.ex (·.1 g)) :
    ∃ a b : G → ℝ, (∀ g, a g ∈ Set.Icc 0 1) ∧ (∀ g, b g ∈ Set.Icc 0 1) ∧ ∀ t, 𝒯 t → ∀ α β, loss ε μ ν a b t α β ≤ η := by
  obtain ⟨sets, optimal⟩ := exists_hard_law (v := η)
    (fun (S : (G → Bool) × (G → Bool)) (x : Subtype 𝒯 × ℝ × ℝ) =>
      loss ε μ ν (fun g => if S.1 g then 1 else 0) (fun g => if S.2 g then 1 else 0) x.1 x.2.1 x.2.2) fun ω => by
    let t (g : G) := ω.ex (·.1.1 g)
    have t_range (g : G) : t g ∈ Set.Icc 0 1 :=
      ⟨ω.const_le_ex fun x => (range _ x.1.2 g).1, ω.ex_le_const fun x => (range _ x.1.2 g).2⟩
    refine ⟨(fun g => t g ≤ ω.ex (·.2.2), fun g => ω.ex (·.2.1) ≤ t g),
      le_of_eq_of_le ?_ (loss_le nonneg le_one t_range (fools (ω.map Prod.fst)) (ω.ex (·.2.1)) (ω.ex (·.2.2)))⟩
    simp only [loss, t, ω.ex_add, ω.ex_sub, ω.ex_const_mul, ω.ex_comm μ, ω.ex_comm ν, decide_eq_true_eq]
  refine ⟨fun g => sets.pr (·.1 g), fun g => sets.pr (·.2 g), fun _ => ⟨sets.pr_nonneg _, sets.pr_le_one _⟩,
    fun _ => ⟨sets.pr_nonneg _, sets.pr_le_one _⟩, fun t mem α β => ?_⟩
  simpa only [loss, Law.pr_eq, sets.ex_add, sets.ex_sub, sets.ex_comm μ, sets.ex_comm ν, sets.ex_mul_const, sets.ex_const]
    using optimal (⟨t, mem⟩, α, β)

/-- The random sets have density `1 - ε`, so they are hard cores. -/
theorem exists_hard_cores [Finite G] {𝒯 : (G → ℝ) → Prop} (nonneg : 0 ≤ ε) (lt_one : ε < 1) (some : 𝒯 t)
    (range : ∀ t, 𝒯 t → ∀ g, t g ∈ Set.Icc 0 1) (fools : ∀ ω : Law (Subtype 𝒯), FoolsTruncations ε η μ ν fun g => ω.ex (·.1 g)) :
    ∃ μ' ν', IsDensePart (1 - ε) μ' μ ∧ IsDensePart (1 - ε) ν' ν ∧ ∀ t, 𝒯 t → μ'.ex t ≤ ν'.ex t + η / (1 - ε) := by
  obtain ⟨a, b, a_range, b_range, optimal⟩ := exists_forall_loss_le nonneg lt_one.le range fools
  simp only [loss, mul_sub, Law.ex_sub, Law.ex_mul_const] at optimal
  -- The loss is an affine function of each threshold and is bounded above, so its slopes are zero.
  have flat {slope bound : ℝ} (bounded : ∀ x, slope * x ≤ bound) : slope = 0 :=
    by_contra fun ne => (bounded ((bound + 1) / slope)).not_gt (by rw [mul_div_cancel₀ _ ne]; exact lt_add_one _)
  let bound := η - (μ.ex fun g => a g * t g) + ν.ex fun g => b g * t g
  have a_density : μ.ex a - (1 - ε) = 0 := flat (bound := bound) fun x => by linarith [optimal t some 0 (-x)]
  have b_density : ν.ex b - (1 - ε) = 0 := flat (bound := bound) fun x => by linarith [optimal t some x 0]
  obtain ⟨μ', dense, mean⟩ := exists_isDensePart a_range (sub_pos.2 lt_one) (sub_eq_zero.1 a_density)
  obtain ⟨ν', dense', mean'⟩ := exists_isDensePart b_range (sub_pos.2 lt_one) (sub_eq_zero.1 b_density)
  refine ⟨μ', ν', dense, dense', fun t mem => ?_⟩
  rw [mean, mean', ← add_div]
  exact div_le_div_of_nonneg_right (by linarith [optimal t mem 0 0]) (sub_pos.2 lt_one).le

/-! ## Quantum distinguishers -/

variable {A : Access Name G} {s Q k : ℕ} (unitary : A.HasUnitaryOracles) (runs : 0 < k)
  (weak : A.Pseudorandom (overhead * k * s) (k * Q) ε μ) (strong : A.Pseudorandom (overhead * k * s) (k * Q) δ ν)
include unitary runs weak strong

/-- The oracle has no state, so a distinguisher can estimate `t` from `k` runs and then stretch an interval of its values. -/
theorem foolsTruncations (test : A.IsTest s Q t) : FoolsTruncations ε (1 / √k + δ) μ ν t := by
  intro α β nonneg le le_one
  obtain ⟨t', test', close⟩ := Access.IsNearTest.exists_truncation (δ := 0) (p := t) ⟨t, test, by simp⟩ unitary runs le
  have mean (ω : Law G) : |α + (β - α) * ω.ex t' - ω.ex fun g => truncate α β (t g)| ≤ 1 / √k / 2 := by
    simpa only [Law.ex_add, Law.ex_const, Law.ex_const_mul, abs_zero, mul_zero, add_zero, div_div, mul_comm (2 : ℝ)]
      using ω.abs_ex_sub_le_const close
  have gap : μ.ex t' - ν.ex t' ≤ ε + δ := by linarith [le_of_abs_le (weak t' test'), neg_le_of_abs_le (strong t' test')]
  linarith [neg_le_of_abs_le (mean μ), le_of_abs_le (mean ν), mul_le_mul_of_nonneg_left gap (sub_nonneg.2 le),
    mul_le_of_le_one_left ((abs_nonneg _).trans (strong t' test')) (show β - α ≤ 1 by linarith)]

/-- **Lemma 10.3.** An `ε`-pseudorandom family has a part of density `1 - ε` that looks like a dense part of `ν`. -/
theorem hard_core_lemma [Finite G] (pos : 0 < s) (nonneg : 0 ≤ ε) (lt_one : ε < 1) :
    ∃ μ' ν', IsDensePart (1 - ε) μ' μ ∧ IsDensePart (1 - ε) ν' ν ∧
      ∀ t, A.IsTest s Q t → μ'.ex t ≤ ν'.ex t + (1 / √k + δ) / (1 - ε) :=
  exists_hard_cores nonneg lt_one (Access.isTest_zero pos) (fun _ test => test.mem_Icc unitary)
    fun ω => foolsTruncations unitary runs weak strong (.ex ω fun t _ => t.2)

end TwoWeak.Cascade
