import SatTimeSpace.Statements
import SatTimeSpace.Constants
import SatTimeSpace.FirstExponent
import SatTimeSpace.FullExponent
import SatTimeSpace.HidingTheInput.Restriction
import SatTimeSpace.Loop
import SatTimeSpace.Optimality
import SatTimeSpace.Encodings
import SatTimeSpace.Models
import SatTimeSpace.Models.Reductions
import SatTimeSpace.Models.TuringMachine
import SatTimeSpace.Models.WordRAM
import SatTimeSpace.Models.LogCostRAM
import SatTimeSpace.Programs
/-!
# The lower bounds

All of them come from `not_solvesIn`, which puts three independent things together:

* the refutation of every small-space algorithm for xSAT₀ (`FirstExponent.lean` and
  `FullExponent.lean`, Sections 6 to 10);
* a simulation of the machine model (`Models`, Lemma 6.4 and Appendix B.2);
* an encoding of xSAT₀ in the problem (`Encodings.lean`, Appendix B.1).

The other statements are proved in `Constants.lean` (the values), `HidingTheInput/Restriction.lean`
(hidden bits), `Loop.lean` (the loop), `Optimality.lean` (the limit of the method), and
`Programs.lean`, `Encodings.lean` and `Models/LogCostRAM.lean` (the checks on the definitions), or in
their folders.
-/
namespace SatTimeSpace
open Filter

/-- Each of the five problems has an encoding of xSAT₀. An instance of 3-SAT is one of SAT. -/
theorem lowerBound {M : Model} {c : ℝ} (refuted : ∃ q : ℚ, 0 < q ∧ c < q ∧ NoAlgorithm q)
    (simulable : M.Simulable) : LowerBound M c := by
  obtain ⟨ε₁, h₁, threeSat⟩ := not_solvesIn refuted simulable threeSatEncoding
  obtain ⟨ε₂, h₂, xSat⟩ := not_solvesIn refuted simulable xSatEncoding
  obtain ⟨ε₃, h₃, sat₀⟩ := not_solvesIn refuted simulable sat₀Encoding
  obtain ⟨ε₄, h₄, xSat₀⟩ := not_solvesIn refuted simulable xSat₀Encoding
  refine ⟨min (min ε₁ ε₂) (min ε₃ ε₄), by positivity, fun F A mem solves => ?_⟩
  simp only [problems, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact threeSat F ((solves.mono le_rfl (by simp)).restrict fun _ _ ⟨φ, _, asked⟩ => ⟨φ, asked⟩)
  · exact threeSat F (solves.mono le_rfl (by simp))
  · exact xSat F (solves.mono le_rfl (by simp))
  · exact sat₀ () (solves.mono le_rfl (by simp))
  · exact xSat₀ () (solves.mono le_rfl (by simp))

/-- **Theorem 1.1.** -/
theorem main_theorem : MainTheorem := fun c below =>
  lowerBound (noAlgorithm_below_cStar c below) RAM.simulable

/-- **Theorem 9.1**, which does not need Section 10. -/
theorem first_bound : FirstBound := fun c below =>
  lowerBound (noAlgorithm_below_c₁ c below) RAM.simulable

theorem headline : Headline := by
  intro F s small solves
  obtain ⟨ε, hε, hard⟩ := main_theorem 1.9087 (lt_trans (by norm_num) values.2.2.2.1)
  exact hard F (SAT F) (by simp [problems])
    (solves.mono (.of_forall fun _ => le_rfl) (by simpa only [zero_add] using small ε hε))

/-- Below c* there is room for a little overhead. -/
theorem exists_room {c : ℝ} (below : c < cStar) :
    ∃ c' c'', c ≤ c' ∧ 0 < c' ∧ c' < c'' ∧ c'' < cStar := by
  have one : 1 < cStar := lt_trans (by norm_num) values.2.2.2.1
  obtain ⟨c'', larger, still⟩ := exists_between (max_lt below one)
  exact ⟨max c 1, c'', le_max_left _ _, one_pos.trans_le (le_max_right _ _), larger, still⟩

/-- The overhead of a simulation by a RAM fits in that room. -/
theorem Model.SimulatedByRAM.lowerBound {M : Model} {c : ℝ} (simulated : M.SimulatedByRAM)
    (below : c < cStar) : LowerBound M c := by
  obtain ⟨c', c'', larger, positive, room, below⟩ := exists_room below
  obtain ⟨δ, hδ, hard⟩ := main_theorem c'' below
  obtain ⟨ε, hε, simulate⟩ := simulated.solvesIn positive.le (lt_min hδ (sub_pos.2 room))
  refine ⟨ε, hε, fun F A mem solves => hard F A mem ?_⟩
  exact (simulate A (solves.mono larger le_rfl)).mono (by linarith [min_le_right δ (c'' - c')])
    (min_le_left _ _)

theorem other_models : OtherModels := fun c below =>
  have refuted := noAlgorithm_below_cStar c below
  ⟨lowerBound refuted TM.simulable, lowerBound refuted Words.simulable,
    logCostRAM.simulatedByRAM.lowerBound below, fun _ simulated => simulated.lowerBound below⟩

/-- A RAM behind a local reduction is a program of a model that can be simulated. -/
theorem other_problems : OtherProblems := by
  intro c below
  obtain ⟨c', c'', larger, positive, room, below⟩ := exists_room below
  obtain ⟨ε, hε, hard⟩ := lowerBound (noAlgorithm_below_cStar c'' below) RAM.simulable.afterReduction
  have ratio : 1 < c'' / c' := (one_lt_div positive).2 room
  have smaller : 0 < ε / (c'' / c') := div_pos hε (one_pos.trans ratio)
  refine ⟨_, smaller, fun F A mem B reduces solves => hard F A mem ?_⟩
  exact (reduces.solvesIn (solves.mono larger le_rfl) positive.le smaller ratio).mono
    (div_mul_cancel₀ _ positive.ne').le (mul_div_cancel₀ _ (one_pos.trans ratio).ne').le

/-- A language in NTIME(n) agrees with 3-SAT on all instances in the DIMACS format. -/
theorem class_separation : ClassSeparation := by
  intro c below
  obtain ⟨ε, hε, hard⟩ := main_theorem c below
  obtain ⟨L, linear, agrees⟩ := sat_in_ntime
  exact ⟨ε, hε, fun contained => hard dimacs (ThreeSAT dimacs) (by simp [problems])
    (Model.SolvesIn.restrict (contained linear) agrees)⟩

end SatTimeSpace
