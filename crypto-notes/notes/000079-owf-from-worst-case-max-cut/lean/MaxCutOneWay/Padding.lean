import MaxCutOneWay.Background.Turing
import MaxCutOneWay.Cuts
import MaxCutOneWay.Padding.Circuits
import MaxCutOneWay.Padding.Programs
import MaxCutOneWay.Threshold

/-!
# A one-way function in the usual form (the end of Section 7)

The function `f_N` is exponentially hard to invert in terms of `N`, and its input has polynomially many bits. So after
padding it is subexponentially hard to invert in terms of the length of its input.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Cryptography Filter Exponential

section
variable (σ : ℚ) (C : ℕ) [CutConstants σ C]

set_option synthInstance.maxSize 4096 in
/-- The input and the output are read and written in polynomial time, so their lengths are polynomial. -/
theorem exists_fitIn : ∃ e, FitIn (fun N => Fin (cutParameters σ C N).copies → (cutParameters σ C N).Seed)
    (fun N => Fin (cutParameters σ C N).copies → (cutParameters σ C N).Puzzle) e := by
  have computed := cutParameters.computed σ C .self
  have lengths := computed.read_input.length.addNat computed.write_output.length
  obtain ⟨e, le⟩ := (polyBounded_of_pbound lengths.pbound).exists_le_pow
  refine ⟨e + 1, e.succ_pos, fun N => (cutParameters σ C N).faithful_output, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with N two
  have both := (le N two).trans (Nat.pow_le_pow_right (two_pos.trans_le two) e.le_succ)
  exact ⟨(Nat.le_add_right ..).trans both, (Nat.le_add_left ..).trans both⟩

theorem efficient_onAllLengths (e : ℕ) : Efficient (onAllLengths (cutFunction σ C) e) :=
  have parameters := cutParameters.computed σ C (Complexity.PTime.self.nthRoot e)
  efficient_iff.2 ((parameters.weaken Str).onStrings .var)

/-- Padding makes exponential security in terms of `N` into subexponential security in the usual form. -/
theorem exists_padded {ε : ℝ} (pos : 0 < ε) : ∃ F : ∀ n, Str n → Str n, Efficient F ∧
    (OneWayForCircuits (cutFunction σ C) (exponential ε) → Subexponentially fun n => OneWay (F n)) ∧
    (OneWayForPrograms (2 ^ ·) (cutFunction σ C) (exponential ε) → SubexponentiallyOneWayForPrograms F) := by
  obtain ⟨e, fit⟩ := exists_fitIn σ C
  refine ⟨onAllLengths (cutFunction σ C) e, efficient_onAllLengths σ C e, (·.padded pos fit), fun oneWay => ?_⟩
  let _ := programs
  have input := Parameters.passable_input _ (cutParameters.sizes σ C).vertices (mul_zero 2).le
  have output := Parameters.passable_output _ (cutParameters.sizes σ C).vertices (mul_zero 2).le
  obtain ⟨δ, δ_pos, secure⟩ := oneWay.padded pos input output fit
  -- A program with this much time can simulate any Turing machine that runs in polynomial time.
  have uniformly := secure.uniformlyOneWay (pow_le_two_pow_power δ_pos) (.of_forall fun _ => by push_cast; rfl)
  exact ⟨uniformly, δ, δ_pos, secure⟩

end

/-- Pad the function of Theorem 7.2. -/
theorem usual_form : UsualForm := by
  intro γ above lt_one
  obtain ⟨c, σ, C, admissible⟩ := exists_admissible_of_threshold above lt_one
  have := admissible.constants
  obtain ⟨F, fast, forCircuits, forPrograms⟩ := exists_padded σ C (half_pos admissible.pos)
  exact ⟨F, fast, fun P problem => (admissible.oneWay (.of_mem problem)).imp (forCircuits ∘ ·) (forPrograms ∘ ·)⟩

/-! ## The front page -/

theorem one_way_functions_exist_above {γ : ℝ} (above : 6 / (9 - ω) < γ) (lt_one : γ < 1) :
    OneWayFunctionsExistIfMaxCutNeeds γ := by
  intro P problem
  obtain ⟨c, σ, C, admissible⟩ := exists_admissible_of_threshold above lt_one
  have := admissible.constants
  obtain ⟨ε, pos, oneWay⟩ := admissible.oneWayIfMaxCutNeeds
  obtain ⟨F, fast, forCircuits, forPrograms⟩ := exists_padded σ C pos
  exact ⟨fun hard => ⟨fun n => n, F, fast, forCircuits ((oneWay 1 P problem).1 hard)⟩,
    fun hard => ⟨F, fast, forPrograms ((oneWay 1 P problem).2 hard)⟩⟩

theorem one_way_functions_from_maxCut : OneWayFunctionsFromMaxCut := fun bound =>
  have ⟨_, _, below, _⟩ := threshold
  one_way_functions_exist_above (below bound) (by norm_num)

theorem one_way_functions_from_maxCut_by_strassen : OneWayFunctionsFromMaxCutByStrassen :=
  have ⟨_, below, _⟩ := threshold
  one_way_functions_exist_above below (by norm_num)

end MaxCutOneWay
