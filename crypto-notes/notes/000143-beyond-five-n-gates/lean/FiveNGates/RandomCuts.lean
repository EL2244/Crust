import Bisection.Transfer
import FiveNGates.RandomCuts.Regions

/-!
# Random cuts of cubic graphs (Section 7)

The transfer lemma of note 000216 on cubic graphs carries a local rule from the tree to any cubic multigraph. The two ends
of an edge are equally likely to be red, so a cut wire is as likely to lead from red to blue as from blue to red.
-/

namespace FiveNGates

open Finset
open Bisection hiding Vertex

variable {V E : Type} [Fintype V] {G : Multigraph V E} {k ν θ : ℝ}

/-- A ball of radius `r` in a cubic graph has at most `3 · 2 ^ r` vertices. -/
theorem sum_near_le [Fintype E] (cubic : G.IsRegularOfDegree 3) (r : ℕ) (w : V) :
    ∑ v, ind (G.toSimpleGraph.edist v w ≤ r) ≤ 3 * 2 ^ r := by
  obtain ⟨ball, small, mem⟩ := exists_ball cubic w r
  refine (sum_le_sum fun v _ => ind_mono fun h => mem v (SimpleGraph.edist_comm.trans_le h)).trans ?_
  exact (sum_ind_mem ball).trans_le (by exact_mod_cast small)

/-- If a party is as likely to hold `u` as `v`, then it is as likely to send from `u` to `v` as from `v` to `u`. -/
theorem RandomRegions.sends_comm (X : RandomRegions V k) {ς : Bool} {u v : V} (same : X.holds ς u = X.holds ς v) :
    X.sends ς u v = X.sends ς v u := by
  have split (u v) : X.law.pr (fun R => u ∈ R ς ∧ v ∈ R ς) + X.sends ς u v = X.holds ς u :=
    X.law.pr_and_add_pr_and_not _ _
  linarith [split u v, split v u, X.law.pr_congr fun R => and_comm (a := u ∈ R ς) (b := v ∈ R ς)]

/-- **Only half of the cut wires point the right way.** In a random coloring that makes every vertex red with the same
probability `p`, each party sends on an edge half as often as the edge is cut. -/
theorem RandomRegions.isCut_of_coloring (X : RandomRegions V k) {p : ℝ} (fair : |p - 1 / 2| ≤ θ)
    (red : ∀ v, X.holds true v = p) (blue : ∀ R ∈ X.law.support, ∀ v, v ∈ R false ↔ v ∉ R true)
    (cut : ∀ e, X.sends true (G.tail e) (G.head e) + X.sends true (G.head e) (G.tail e) ≤ ν) : X.IsCut G ν θ where
  disjoint R hR v := by simp [blue R hR, em]
  le_holds ς v := by
    have : X.holds false v = 1 - X.holds true v :=
      (X.law.pr_congr_support fun R hR => blue R hR v).trans (Law.pr_not ..)
    cases ς <;> linarith [(abs_le.1 fair).1, (abs_le.1 fair).2, red v]
  sends_le ς e := by
    have : X.sends false (G.tail e) (G.head e) = X.sends true (G.head e) (G.tail e) :=
      X.law.pr_congr_support fun R hR => by simp [blue R hR, and_comm]
    cases ς <;> linarith [cut e, X.sends_comm ((red (G.tail e)).trans (red (G.head e)).symm)]

/-- **Lemma 7.2**, in the form in which we use it: a local rule gives a random cut of every cubic multigraph. -/
theorem hasRandomCuts_of_rule {R r : ℕ} {col : Rule} (rule : IsLocalRule R col) (radius : R ≤ r)
    (narrow : cutProbability col ≤ ν) (fair : bias col ≤ θ) : HasRandomCuts ν θ (3 * 2 ^ r) := by
  intro V E _ _ G cubic
  obtain ⟨color, measurable, red, cut, reads⟩ := transfer R col rule V E G cubic
  have wider {v w} (h : G.toSimpleGraph.edist v w ≤ R) : G.toSimpleGraph.edist v w ≤ r := h.trans (Nat.cast_le.2 radius)
  let X : RandomRegions V (3 * 2 ^ r) := {
    region := fun U ς => {v | color U v = ς}
    measurable := fun _ _ => measurable.eval.eq measurable_const
    reads := fun v => {w | G.toSimpleGraph.edist v w ≤ r}
    dependsOn := fun ς v U U' same => congrArg (· = ς) (reads v fun w hw => same w (wider hw))
    few := sum_near_le cubic r }
  refine ⟨X, X.isCut_of_coloring fair (fun v => (X.pr_law _).trans (red v)) (X.of_mem_support (by simp [X]))
    fun e => le_of_eq_of_le ?_ ((cut e).trans narrow)⟩
  rw [RandomRegions.sends, RandomRegions.sends, ← X.law.pr_or_of_disjoint fun _ h h' => h.2 h'.1, X.pr_law]
  exact congrArg _ (Set.ext fun U => by cases h : color U (G.tail e) <;> simp [X, h])

end FiveNGates
