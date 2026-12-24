import RefutingSat.Dense.System
import RefutingSat.Dense.Tests.Drawing
import RefutingSat.Dense.Tests.TreeErrors

/-!
# Steps (Section 10.1)

A step follows each tree with the same probability `1 / M`, where `M` is slightly above the mean number of trees. So a
step is exactly as likely as its reverse. Trees that begin or end at a state with more than `M` trees are not used, and
with the remaining probability the step fails and stays where it is.
-/

noncomputable section
namespace RefutingSat.Dense.Trees
open Complexity Finset

variable {V J P I T : Type} [Fintype T] (W : Trees V J P I T) (M : ℕ) (H : P → Layer V J)

/-- The tree fits the state, and there are at most `M` trees at each of its two ends. -/
def Admissible (a : V) (S : I → V) (t : T) : Prop :=
  W.Fits H a S t ∧ W.count H a S ≤ M ∧ W.count H a (W.next H a S t) ≤ M

theorem few_admissible (a : V) (S : I → V) : ∑ t, indicator (W.Admissible M H a S t) ≤ M := by
  by_cases few : W.count H a S ≤ M
  · exact (sum_le_sum fun _ _ => indicator_mono And.left).trans few
  · simp [Admissible, few]

variable [NeZero M]

/-- The tree of a step, or `none` if it fails. -/
def choice (a : V) (S : I → V) : Law (Option T) := draw M (W.Admissible M H a S)

/-- A step that absorbs `a` from the state `S`. It gives the new state and the sum of the right sides. -/
def step (a : V) (S : I → V) : Law ((I → V) × F2) :=
  (W.choice M H a S).map fun o => o.elim (S, 0) fun t => (W.next H a S t, W.parity H a t)

theorem pr_choice {E : Option T → Prop} (succeeds : ¬E none) (a : V) (S : I → V) :
    (W.choice M H a S).pr E = (∑ t, indicator (W.Admissible M H a S t ∧ E (some t))) / M := by
  rw [← ex_indicator, choice, ex_draw (W.few_admissible M H a S)]
  simp [succeeds, indicator_and]

theorem pr_step_of_ne (a : V) {S S' : I → V} (ne : S ≠ S') :
    (W.step M H a S).pr (·.1 = S') = W.paths H a S S' * indicator (W.count H a S ≤ M ∧ W.count H a S' ≤ M) / M := by
  rw [step, Law.pr_map, pr_choice _ _ _ (by exact ne), paths, sum_mul]
  simp only [← indicator_and]
  refine congrArg (· / _) (sum_congr rfl fun t _ => congrArg _ (propext ⟨?_, ?_⟩))
  · rintro ⟨⟨fits, few⟩, rfl⟩
    exact ⟨⟨fits, rfl⟩, few⟩
  · rintro ⟨⟨fits, rfl⟩, few⟩
    exact ⟨⟨fits, few⟩, rfl⟩

variable [Fintype V] [Nonempty V] [Fintype I]

/-- The probability that a step fails, for a uniform variable and a uniform state. -/
def failure (H : P → Layer V J) : ℝ :=
  (unif V).ex fun a => (unif (I → V)).ex fun S => (W.choice M H a S).pr (· = none)

variable [Fintype J] [Nonempty J] [Fintype P] [Nonempty P]

/-- The equations of all the layers, with these steps. -/
def system (H : P → Layer V J) : System V I where
  equation a := law fun r : P × J => H r.1 (a, r.2)
  step := W.step M H

variable {W M H} {μ : ℝ} {Λ : ℕ}

/-- A union of expanders is an expander. -/
theorem mixes_union {γ : ℝ} {third : Bool} (mixes : ∀ p, (H p).Mixes γ third) (f : V → ℝ) :
    ((unif V).ex fun a =>
      (((law fun r : P × J => H r.1 (a, r.2)).ex fun e => f (neighbor third e)) - (unif V).ex f) ^ 2)
      ≤ γ ^ 2 * (unif V).ex fun a => f a ^ 2 := by
  refine le_trans ?_ ((unif P).ex_le_const fun p => mixes p f)
  rw [Law.ex_comm (unif P)]
  refine Law.ex_mono _ fun a => le_trans (le_of_eq ?_) (Law.ex_sq_le _ _)
  rw [Law.ex_sub, Law.ex_const, ex_law, ex_unif_pair]

/-- The equation of a step is wrong only if the step fails or follows a wrong tree. -/
theorem step_error_le (absorbs : W.Absorbs μ) (below : μ ≤ M) (mixes : ∀ p third, (H p).Mixes (tolerance Λ) third)
    (rare : W.failure M H ≤ tolerance Λ) (few_nodes : 2 * Fintype.card P + 1 ≤ Λ) (c : F2) (x : V → F2) :
    ((unif V).ex fun a => (unif (I → V)).ex fun S =>
      (W.step M H a S).pr fun s => x a + ∑ i, x (S i) + ∑ i, x (s.1 i) ≠ c * s.2) ≤
    Λ * (((unif V).ex fun a => (law fun r : P × J => H r.1 (a, r.2)).pr fun e => x a + x e.1 + x e.2.1 ≠ c * e.2.2) +
      tolerance Λ) := by
  have M_pos : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have γ_nonneg : 0 ≤ tolerance Λ := by unfold tolerance; positivity
  have one_step (a S) : ((W.step M H a S).pr fun s => x a + ∑ i, x (S i) + ∑ i, x (s.1 i) ≠ c * s.2) ≤
      (W.choice M H a S).pr (· = none) + W.wrong H c x a S / M := by
    rw [step, Law.pr_map, ← Law.pr_and_add_pr_and_not _ _ (· = none)]
    refine add_le_add (Law.pr_mono _ fun _ => And.right) ?_
    rw [pr_choice _ _ _ (by simp)]
    exact div_le_div_of_nonneg_right (sum_le_sum fun t _ => indicator_mono fun h => ⟨h.1.1, h.2.1⟩) M_pos.le
  have error : ((unif V).ex fun a => (law fun r : P × J => H r.1 (a, r.2)).pr
      fun e => x a + x e.1 + x e.2.1 ≠ c * e.2.2) = (unif P).ex fun p => (H p).error c x := by
    simp only [← ex_indicator, ex_law, ex_unif_pair]
    exact Law.ex_comm ..
  have error_nonneg : 0 ≤ (unif P).ex fun p => (H p).error c x := error ▸ Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _
  have trees := absorbs _ γ_nonneg H mixes c x
  rw [sum_eq_card_mul_ex_unif, Law.ex_add, Law.ex_const] at trees
  replace trees := (div_le_iff₀' M_pos).2 (trees.trans (mul_le_mul_of_nonneg_right below (by positivity)))
  have nodes : (2 * Fintype.card P + 1 : ℝ) ≤ Λ := by exact_mod_cast few_nodes
  refine (Law.ex_mono _ fun a => Law.ex_mono _ (one_step a)).trans ?_
  simp only [Law.ex_add, Law.ex_div_const]
  refine (add_le_add rare trees).trans ?_
  rw [error]
  nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card P)) error_nonneg]

/-- The conditions (Spectrum) and (Steps) of Definition 10.3 give all that the walks need. -/
theorem quasirandom (reversible : W.Reversible) (absorbs : W.Absorbs μ) (below : μ ≤ M)
    (mixes : ∀ p third, (H p).Mixes (tolerance Λ) third) (rare : W.failure M H ≤ tolerance Λ)
    (few_nodes : 2 * Fintype.card P + 1 ≤ Λ) (few_slots : 2 * Fintype.card I ≤ Λ)
    (few_states : Fintype.card V ^ Fintype.card I ≤ 2 ^ Λ) : (W.system M H).Quasirandom Λ where
  few_slots := few_slots
  few_states := few_states
  mixes_second := mixes_union (mixes · false)
  mixes_third := mixes_union (mixes · true)
  reversible a S S' := by
    rcases eq_or_ne S S' with rfl | ne
    · rfl
    · simp only [system]
      rw [pr_step_of_ne _ _ _ a ne, pr_step_of_ne _ _ _ a ne.symm, reversible, and_comm]
  absorbs x := by
    have := step_error_le absorbs below mixes rare few_nodes 1 x
    simp only [one_mul] at this
    exact this
  absorbs_homogeneous x := by
    have := step_error_le absorbs below mixes rare few_nodes 0 x
    simp only [zero_mul] at this
    exact this

end RefutingSat.Dense.Trees
