import MaxCutOneWay.Cuts.Finding
import MaxCutOneWay.Statements

/-!
# Trying every cut

For exponents above 1 the assumption fails in both models, as it should. We search for a cut of a given short weight.
Long weights and the maximum are then handled as in Lemma 9.3.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles MerklePuzzles.Cuts Filter Exponential

theorem try_every_cut [Model] : DecidesShort atTop 1 fun N => N := by
  intro Q T _ _
  have : Count (fun N => Fin N → Fin 2) 1 := ⟨grows_two_pow⟩
  have tests : Fast 1 fun N (p : Terms N (Fin (Q N)) × Fin (T N)) (x : Fin N → Fin 2) =>
    decide (total (fun u v a b => p.1 u v a b) x = p.2) := .of_local
  refine computes_any tests.computes fun N p => ?_
  simp only [decide_eq_true_eq]
  rfl

theorem ReducesToExactWeight.solvedIn {P : ℕ → Problem} (problem : ReducesToExactWeight P) {γ : ℝ} (lt : 1 < γ) :
    SolvedIn γ P := by
  let _ := circuitsAndPrograms
  obtain ⟨input, output, A, realized, solves⟩ := problem.solvable try_every_cut le_rfl
  rw [inf_idem] at solves
  have explicit {t : ℝ} (lt : 1 < t) : Explicit (2 ^ ·) A (exponential t) :=
    funext (scale_rpow t) ▸ realized.explicit input output lt
  refine ⟨?_, A, (explicit lt).1, solves⟩
  -- A slightly smaller circuit leaves room to remove the coins.
  obtain ⟨t, slower, faster⟩ := exists_between lt
  filter_upwards [(explicit slower).2, solves, problem.without_coins (by linarith) faster]
    with N small solves deterministic using deterministic ⟨A N, small, solves⟩

theorem exhaustive_search_solves : ExhaustiveSearchSolves := by
  rintro P (problem | ⟨c, rfl⟩) γ lt
  · exact (ReducesToExactWeight.of_mem problem).solvedIn lt
  · obtain ⟨circuits, A, fast, solves⟩ := (reduces_lastMaxCut c).solvedIn lt
    exact ⟨circuits.mono fun _ => solvedWithoutCoins_findMaxCut, A, fast, solves.mono fun _ => solvedBy_findMaxCut⟩

end MaxCutOneWay
