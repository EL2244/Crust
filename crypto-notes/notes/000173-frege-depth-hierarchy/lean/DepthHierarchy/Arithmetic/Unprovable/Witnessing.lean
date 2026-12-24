import DepthHierarchy.Arithmetic.Unprovable.Truth
/-!
# A witnessing theorem

If induction at level `d + 1` proves a search problem total, then a fixed finite set of requests finds a solution. Otherwise every
finite set could be met without finding one, and the limit of these failures would be a model in which there is no solution.

This takes the place of the two results that the paper quotes, the theorem of Buss and Krajíček on local search and Pollett's on
strict formulas. A request for the largest witness does the work of the solution of least cost.
-/
namespace DepthHierarchy.Arithmetic.Unprovable
open Filter

/-- The limit contains a solution for each input, and almost all attempts confirm it. -/
theorem Limit.exists_solution {d : ℕ} (W : Limit d) {Q : Formula 2} (hQ : IsSigma 1 Q) (total : ProvesTotal (d + 1) Q)
    (b : Name) : ∃ y, ∀ᶠ i in W.U, Forces (W.ℓ i) (W.L i) Q ![W.val i b, W.val i y] true := by
  obtain ⟨y, solves⟩ := W.elem_surjective.exists.1 (total.exists_solution (W.elem b))
  have forced := (W.realize_iff_forced (hQ.mono (by omega)) ![b, y]).1 (by rwa [← FinVec.map_eq])
  exact ⟨y, forced.mono fun i h => by rwa [← FinVec.map_eq] at h⟩

/-- **Finitely many requests solve a provably total search problem.** -/
theorem witnessing {d : ℕ} {Q : Formula 2} (hQ : IsSigma 1 Q) (total : ProvesTotal (d + 1) Q) : ∃ F, Witnesses d F Q := by
  classical
  by_contra none
  simp only [Witnesses, not_exists, not_forall] at none
  choose ℓ L c short met unsolved using none
  let W : Limit d :=
    { I := Finset Name, U := .of atTop, ℓ, L, val := c, short
      met a := Ultrafilter.of_le _ ((eventually_ge_atTop {a}).mono fun F hF => met F a (Finset.singleton_subset_iff.1 hF)) }
  obtain ⟨y, forced⟩ := W.exists_solution hQ total .input
  obtain ⟨F, forces⟩ := forced.exists
  exact unsolved F _ forces

end DepthHierarchy.Arithmetic.Unprovable
