import Shared.Complexity.WordRAM.Fast.Step
import Shared.Probability.PMF
import VariableDensity.Scheme.Time.Formats
import VariableDensity.Scheme.Time.Stream

/-!
# The notion of expected time behaves as it should

It agrees with the shared library's notion of a run of fixed length, in both directions. What a machine prints determines the
keys or the ciphertext. And printing takes a step for each bit, so the exponent 3 in the running time of the scheme cannot
be lowered.
-/

noncomputable section
namespace VariableDensity
open Complexity.WordRAM Function MeasureTheory
open scoped ENNReal

variable {M : Machine} {x y : List ℕ} {r : ℕ → ℕ} {μ : Law (List ℕ)} {t T : ℕ}

/-- The running time is a random variable, so its integral is its expectation. -/
theorem measurable_runningTime : Measurable fun r => (runningTime M x r : ℝ≥0∞) := by
  classical
  simp only [runningTime, ENat.toENNReal_iInf, iInf_eq_if]
  exact .iInf fun t => Measurable.of_discrete.comp (.ite (by measurability) measurable_const measurable_const)

theorem outputs_disjoint : Pairwise (Disjoint on fun y => {r | ∃ t, Halts M x r y t}) := fun _ _ ne =>
  Set.disjoint_left.2 fun _ ⟨_, halts⟩ ⟨_, halts'⟩ => ne (halts.unique halts')

/-! ## Runs of fixed length -/

/-- A machine that always halts within `t` steps, with the law `μ`, draws from `μ` in expected time `t`. -/
theorem draws_of_outputsLaw (h : M.OutputsLaw x μ t) : Draws M x μ t where
  output y := by
    refine h.2 ▸ Eq.trans (congrArg _ (Set.ext fun r => ?_))
      (randomWords_real fun r => (M.program.run _ x (List.ofFn r) t).output = y)
    obtain ⟨y', halts⟩ : ∃ y', Halts M x r y' t := h.1 _
    exact ⟨fun ⟨_, other⟩ => halts.2.trans (halts.unique other), fun same => ⟨t, halts.1, same⟩⟩
  time := (lintegral_mono fun r => ENat.toENNReal_mono (runningTime_le (h.1 _))).trans (by simp)

/-- Markov's inequality for the running time. -/
theorem Draws.rarely_running (h : Draws M x μ T) (t : ℕ) :
    (randomWords (M.wordLength x)).real (running M x t) ≤ T / (t + 1) := by
  have late {r : ℕ → ℕ} (still : r ∈ running M x t) : (t + 1 : ℕ) ≤ runningTime M x r :=
    le_iInf₂ fun _ ⟨y, halts⟩ => Nat.cast_le.2 (Nat.lt_of_not_le fun le => still ⟨y, halts.mono le⟩)
  have markov : (t + 1 : ℕ) * randomWords (M.wordLength x) (running M x t) ≤ T := by
    refine le_trans ?_ ((mul_meas_ge_le_lintegral measurable_runningTime (t + 1 : ℕ)).trans h.time)
    gcongr
    exact fun r still => ENat.toENNReal_mono (late still)
  rw [le_div_iff₀' (by positivity), ← Nat.cast_succ, Measure.real]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using ENNReal.toReal_mono (by finiteness) markov

/-- Conversely, a machine with expected time `T` can be stopped after `t` steps. What it has printed by then is within the
statistical distance `T / (t + 1)` of `μ`. -/
theorem Draws.close_outputLaw (h : Draws M x μ T) (t : ℕ) :
    Close (T / (t + 1)) μ (M.program.outputLaw (M.wordLength x) x t) := close_of_pr_le fun E => by
  classical
  let printed (r : Fin t → ℕ) : Prop := E (M.program.run (M.wordLength x) x (List.ofFn r) t).output
  calc μ.pr E = (randomWords (M.wordLength x)).real (⋃ y ∈ μ.support.filter E, {r | ∃ t, Halts M x r y t}) := by
        rw [measureReal_biUnion_finset (outputs_disjoint.set_pairwise _) fun _ _ => by measurability]
        simp only [μ.pr_eq_sum_support, h.output]
    _ ≤ (randomWords (M.wordLength x)).real ({r | printed fun i => r i} ∪ running M x t) :=
        measureReal_mono <| Set.iUnion₂_subset fun y mem r ⟨_, halts⟩ => or_iff_not_imp_left.2 fun other ⟨_, early⟩ =>
          other ((congrArg E (early.2.trans (early.unique halts))).mpr (Finset.mem_filter.1 mem).2)
    _ ≤ _ := (measureReal_union_le _ _).trans (add_le_add (randomWords_real printed).le (h.rarely_running t))

/-! ## Printing loses nothing, and takes time -/

theorem RAM.HasFormat.injective {X : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Written (X N)] {n : ℕ → ℕ} (h : RAM.HasFormat X n)
    (N : ℕ) : Injective (write : X N → List ℕ) := fun x y same => by
  obtain ⟨read, -, correct⟩ := h.read
  exact (correct N x (fun i => (write x)[i]?) 0 fun i _ => by rw [Nat.zero_add]).symm.trans
    (correct N y _ 0 fun i _ => by rw [Nat.zero_add, same])

open RAM.HasFormat in
/-- Different keys are written differently, and so are different ciphertexts. -/
theorem write_injective (N : ℕ) :
    Injective (write : PublicKey N × SecretKey N → List ℕ) ∧ Injective (write : Ciphertext N → List ℕ) :=
  ⟨((matrix.pair string).array.pair string.array).injective N, (string.pair .bit).array.injective N⟩

theorem Halts.length_le (h : Halts M x r y t) : y.length ≤ runningTime M x r := le_iInf₂ fun _ ⟨_, h'⟩ => by
  rw [h.unique h', ← h'.2]
  exact Nat.cast_le.2 (M.program.length_output_le ..)

/-- The expected time is at least the expected length of the output. -/
theorem Draws.ex_length_le (h : Draws M x μ T) : (μ.ex fun y => y.length) ≤ T := by
  let outputs (y : List ℕ) : Set (ℕ → ℕ) := {r | ∃ t, Halts M x r y t}
  have measurable (y : List ℕ) : MeasurableSet (outputs y) := by measurability
  rw [← ENNReal.ofReal_le_natCast, μ.ofReal_ex fun _ => Nat.cast_nonneg _]
  calc _ = ∑' y, ∫⁻ _ in outputs y, y.length ∂randomWords (M.wordLength x) := by simp [← h.output, outputs, mul_comm]
    _ ≤ ∑' y, ∫⁻ r in outputs y, runningTime M x r ∂randomWords (M.wordLength x) := ENNReal.tsum_le_tsum fun y =>
        setLIntegral_mono' (measurable y) fun r ⟨_, halts⟩ => ENat.toENNReal_mono halts.length_le
    _ = ∫⁻ r in ⋃ y, outputs y, runningTime M x r ∂randomWords (M.wordLength x) :=
        (lintegral_iUnion measurable outputs_disjoint _).symm
    _ ≤ T := (setLIntegral_le_lintegral _ _).trans h.time

/-- No machine prints the keys, with one bit in each word, in expected time below `N ^ 3`. -/
theorem cube_le_time {N : ℕ} (h : Draws M [N] ((scheme N).gen.map write) T) : N ^ 3 ≤ T := by
  refine Nat.cast_le.1 (le_trans ((scheme N).gen.const_le_ex (φ := fun keys => (write keys).length) fun keys => ?_)
    h.ex_length_le)
  have length : (write keys).length = N * (N * N + N) + N * N := by simp [write]
  exact Nat.cast_le.2 (by linarith [(N * N).zero_le])

end VariableDensity
