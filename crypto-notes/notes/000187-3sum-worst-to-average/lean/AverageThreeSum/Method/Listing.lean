import AverageThreeSum.Definitions.Problems
import AverageThreeSum.Method.Collect
import MerklePuzzles.Method.Tables

/-!
# What the solver promises, and what the reduction needs

Triples and cliques are both the hyperedges `j` of a hypergraph `H`. A table `W` has an entry at each position of the
hypergraph, and `j` is a *zero* of the table if the sum `H.sum W j` of the entries on `j` is zero.

The solver finds a planted hyperedge now and then. The reduction needs all the zeros of a uniform table, almost always.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles
open scoped BigOperators

variable {C E J P V : Type} [Fintype C] [AddCommGroup V] [Finite V]

theorem expect_eq_ex [Fintype J] [Nonempty J] (f : J → ℝ) : 𝔼 j, f j = (unif J).ex f :=
  (Fintype.expect_eq_sum_div_card f).trans (ex_unif J f).symm

/-- The probability that `A` lists `j`, when it is given uniform entries and the sum of those on `j`. -/
def listsTarget [Finite E] (position : J → C → E) (A : (E → V) × V → Law (Set J)) (j : J) : ℝ :=
  (unif (E → V)).ex fun h => (A (h, ∑ t, h (position j t))).pr (j ∈ ·)

variable [AddCommGroup J] [AddCommGroup P] [Finite P] (H : Hypergraph J C P)

/-- On a uniform table, the probability that a given hyperedge is a zero and is not listed is at most `ε`. This takes
the place of **Definition 6.5.** -/
def MissesAtMost (list : Table C P V → Law (Set J)) (ε : ℝ) : Prop :=
  ∀ j, ((unif (Table C P V)).ex fun W => (list W).pr fun S => H.sum W j = 0 ∧ j ∉ S) ≤ ε

variable {H} in
theorem MissesAtMost.nonneg {list : Table C P V → Law (Set J)} {ε : ℝ} (h : MissesAtMost H list ε) : 0 ≤ ε :=
  (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..).trans (h 0)

/-- To analyse `t` trials, fix a zero `j` and its entries `a`, and let the other entries be uniform. -/
theorem missesAtMost_collect {trial : Table C P V → Law (Set J)} {t : ℕ} {ε : ℝ} (nonneg : 0 ≤ ε)
    (h : ∀ j (a : C → V), ∑ i, a i = 0 →
      ((unif (Table C P V)).ex fun W => (1 - (trial (H.plant j a W)).pr (j ∈ ·)) ^ t) ≤ ε) :
    MissesAtMost H (fun W => collect fun _ : Fin t => trial W) ε := by
  intro j
  rw [H.ex_plant j]
  refine Law.ex_le_const _ fun a => ?_
  by_cases zero : ∑ i, a i = 0
  · simpa only [Hypergraph.sum_plant, zero, true_and, pr_notMem_collect] using h j a zero
  · simpa only [Hypergraph.sum_plant, zero, false_and, Law.pr_false, Law.ex_const] using nonneg

end AverageThreeSum
