import Shared.Cryptography.Ideal.RandomOracle
import Shared.Cryptography.Ideal.Transcripts
import Shared.Probability.Concentration.Binomial
/-!
# What the two security proofs share

In the real world, the probability of a transcript is the number of solutions times the probability of each. In the ideal world,
only the number of queries that receive a given answer matters.

The paper assumes that the distinguisher makes exactly `q` distinct queries, so that this number is binomial. Here it may repeat
queries, stop early and consult other instances in between, and we show that the binomial distribution is still an upper bound.
-/
noncomputable section
open Finset Cryptography
open Fintype (card)

namespace MirrorTheory

/-- If each good value of `value` occurs together with `E` with probability at least `c`, these probabilities add up. -/
theorem count_mul_le_pr {α Γ : Type} [Fintype Γ] [Nonempty Γ] {μ : Law α} {E : α → Prop} (value : α → Γ) {good : Γ → Prop}
    {c : ℝ} (each : ∀ g, good g → c ≤ μ.pr fun a => value a = g ∧ E a) : (unif Γ).pr good * card Γ * c ≤ μ.pr E := by
  classical
  rw [pr_unif, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), ← nsmul_eq_mul, ← sum_const,
    μ.pr_eq_sum_fiber E value]
  exact (sum_le_sum fun g hg => each g (mem_filter.1 hg).2).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Law.pr_nonneg _ _)

theorem ex_binomial_succ {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) (φ : ℕ → ℝ) :
    (binomial (n + 1) p).ex φ = p * ((binomial n p).ex fun a => φ (a + 1)) + (1 - p) * (binomial n p).ex φ := by
  simp [binomial_succ, ex_coin h0 h1, add_comm 1]

variable {X Q R α : Type} [Fintype X] [DecidableEq Q] [DecidableEq R]

/-- The number of different queries of the form `query x` that have the answer `z` in the transcript `τ`. -/
def occurrences (query : X → Q) (z : R) (τ : List (Q × R)) : ℕ := #{x | (query x, z) ∈ τ}

theorem occurrences_fresh {query : X → Q} (inj : query.Injective) {τ : List (Q × R)} {x : X}
    (fresh : query x ∉ τ.map Prod.fst) (z r : R) :
    occurrences query z (τ ++ [(query x, r)]) = if r = z then occurrences query z τ + 1 else occurrences query z τ := by
  classical
  unfold occurrences
  split_ifs with h
  · have new : x ∉ ({x | (query x, z) ∈ τ} : Finset X) := fun old => fresh (List.mem_map.2 ⟨_, (mem_filter.1 old).2, rfl⟩)
    rw [← card_insert_of_notMem new]
    exact congrArg Finset.card (by ext; simp [h, inj.eq_iff, or_comm])
  · exact congrArg Finset.card (by ext; simp [Ne.symm h])

/-- **Adaptivity does not help to repeat an answer.** Among at most `q` queries to a random oracle, the number with the answer `z`
is dominated by a binomial variable. Other queries are free. -/
theorem ex_occurrences_le [Finite Q] [Fintype R] [Nonempty R] {A : QueryAlg Q R α} {cost : Q → ℕ} {q : ℕ}
    (hA : A.CostsAtMost cost q) {query : X → Q} (inj : query.Injective) (paid : ∀ x, cost (query x) = 1) (z : R) {φ : ℕ → ℝ}
    (mono : Monotone φ) :
    ((randomOracle Q R).ex fun O => φ (occurrences query z (A.trace O))) ≤ (binomial q (1 / card R)).ex φ := by
  have succ := ex_binomial_succ ((pr_unif_eq z).subst (Law.pr_nonneg _ _)) ((pr_unif_eq z).ge.trans (Law.pr_le_one _ _))
  -- The final mean, if `z` has occurred `a` times and `m` new queries follow.
  let Φ (m a : ℕ) : ℝ := (binomial m (1 / card R)).ex fun b => φ (a + b)
  have next (m a : ℕ) : Φ (m + 1) a = (unif R).ex fun r => Φ m (if r = z then a + 1 else a) := by
    simp only [apply_ite (Φ m), Law.ex_ite, pr_unif_eq]
    simp only [Φ, succ, add_assoc, add_comm 1]
  have more (a : ℕ) : Monotone (Φ · a) := monotone_nat_of_le_succ fun m =>
    (Law.const_le_ex _ fun r => Law.ex_mono _ fun b => mono (by split_ifs <;> omega)).trans (next m a).ge
  refine (hA.ex_le_potential (φ := fun τ => φ (occurrences query z τ)) (fun m τ => Φ m (occurrences query z τ))
    (fun m τ _ _ => ?_) fun m τ y hτ _ => ?_).trans_eq (by simp [Φ, occurrences])
  · exact (more _ m.zero_le).trans_eq' (by simp [Φ, binomial_zero])
  by_cases new : ∃ x, query x = y ∧ y ∉ τ.map Prod.fst
  · obtain ⟨x, rfl, fresh⟩ := new
    simp only [paid, next, occurrences_fresh inj fresh, ← given_randomOracle_fresh hτ fresh, Law.ex_map, le_rfl]
  · refine Law.ex_le_const_support _ fun O hO => (more _ (m.le_add_right _)).trans_eq' ?_
    refine congrArg (Φ m #·) (filter_congr fun x _ => ?_)
    have known (e : query x = y) : (y, O y) ∈ τ := by
      obtain ⟨old, mem, rfl⟩ := List.mem_map.1 (by_contra fun fresh => new ⟨x, e, fresh⟩)
      rwa [(hτ.mem_support.1 hO).2 old mem]
    grind

end MirrorTheory
