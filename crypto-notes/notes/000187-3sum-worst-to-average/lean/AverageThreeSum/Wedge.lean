import AverageThreeSum.Introduction
import AverageThreeSum.Wedge.MustRead
import AverageThreeSum.Wedge.Search

/-!
# The two exponents (inequality (1.1))

The lower bound on the exponent of random lists is Theorem 1.1, which applies because no solver is sublinear. The upper
bound holds because an algorithm that decides 3SUM also finds a solution, and a random list has one with constant
probability. That search has a linear overhead, so we also use that no algorithm for the worst case is sublinear.
-/

namespace AverageThreeSum

theorem wedge : Wedge := fun cost Q problem => by
  let worst := {τ | ∀ c, Solvable cost (Q c) τ}
  let random := {ϑ | ∃ p > (0 : ℝ), HasSolver cost randomThreeSum ϑ fun _ => p}
  have textbook : ∀ τ > 2, τ ∈ worst := fun τ lt c => (threeSum_quadratic cost lt Q problem c).solvable
  have worst_linear : ∀ τ ∈ worst, 1 ≤ τ := fun τ solvable => (solvable 1).one_le problem
  have random_linear : ∀ ϑ ∈ random, 1 ≤ ϑ := fun ϑ ⟨_, pos, solver⟩ => solver.one_le pos
  have search : ∀ τ ∈ worst, ∀ ϑ > τ, ϑ ∈ random := fun τ solvable ϑ lt =>
    ⟨1 / 20, by norm_num, (solvable 4).finds problem (worst_linear τ solvable) lt⟩
  have reduction : ∀ ϑ ∈ random, ∀ τ > 2 - (2 - ϑ) / 6, τ ∈ worst := fun ϑ ⟨_, pos, solver⟩ τ lt =>
    solver.threeSum pos (solver.one_le pos) lt Q problem
  -- The rest is about infima.
  have at_most {S : Set ℝ} {a : ℝ} (linear : ∀ b ∈ S, 1 ≤ b) (above : ∀ b > a, b ∈ S) : sInf S ≤ a :=
    le_of_forall_gt_imp_ge_of_dense fun b lt => csInf_le ⟨1, linear⟩ (above b lt)
  have cubic : 3 ∈ worst := textbook 3 (by norm_num)
  have nonempty : random.Nonempty := ⟨4, search 3 cubic 4 (by norm_num)⟩
  have lower : 6 * sInf worst - 10 ≤ sInf random :=
    le_csInf nonempty fun ϑ solver => by linarith [at_most worst_linear (reduction ϑ solver)]
  have upper : sInf random ≤ sInf worst :=
    le_csInf ⟨3, cubic⟩ fun τ solvable => at_most random_linear (search τ solvable)
  exact ⟨le_csInf nonempty random_linear, ⟨lower, upper⟩, at_most worst_linear textbook⟩

end AverageThreeSum
