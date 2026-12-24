import LossyFunctions.Cycle.ClawFree
import LossyFunctions.Cycle.Lossy
import LossyFunctions.Meter.ClawFree
import LossyFunctions.Sorting.Reduction
import LossyFunctions.Setting.Classical
import Shared.Cryptography.OneWay.Generator

/-!
# The two halves of the proof, against Boolean circuits

`Meter/` and `Sorting/` show that no observer tells two random tables apart. Here that becomes the indistinguishability
of two obfuscated programs.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime Circuits

variable {O : PerfectObfuscator} {P : PermutableFamily}

theorem PerfectObfuscator.Confuses.mono {size a b S S' : ℕ} {ε ε' : ℝ} {K : Type} [Finite K] [Nonempty K] {g g' : K → Str a → Str b}
    (h : O.Confuses size g g' S ε) (hS : S' ≤ S) (hε : ε ≤ ε') : O.Confuses size g g' S' ε' :=
  fun C C' e e' => (h C C' e e').mono hS hε

/-- **Proposition 9.1,** for the obfuscated programs. -/
theorem clawProgram_confuses (oneWay : OneWayFunctionExists Subexponentially) (hO : O.Secure) (hP : P.Secure)
    (hard : SZKHard) : ∀ᶠ d in atTop, ∀ S : Sizes, S.Exceed d →
      Polynomially fun n => O.Confuses (S.size n) (clawProgram P false n (S.k n)) (clawProgram P true n (S.k n)) := by
  obtain ⟨A, inSZK, hard⟩ := hard
  refine (polynomially_of_settings (fun _ n k size => O.Confuses size (clawProgram P false n k) (clawProgram P true n k))
    (fun _ _ _ _ _ _ _ _ h => h.mono) fun u r n k size setting => ?_).mono
    fun _ secure S exceeds => secure S exceeds (fun n => n) ⟨1, by simp⟩
  have := hasGenerator oneWay.generatorExists
  exact confuses (obfuscator_hides hO) setting.fits _ _ fun F hF => (modes_alike (setting.ur.trans_le setting.rn) setting.nk
    (permutations_hide hP) inSZK.polarizable (noAttackerSolves hard setting.polynomial) hF).symm

/-- **The meter: (i) implies (ii).** -/
theorem clawFree_of_SZKHard (oneWay : OneWayFunctionExists Subexponentially) (hO : O.Secure) (hP : P.Secure) :
    SZKHard → ∃ F, IsDualModeClawFree F := by
  intro hard
  have secure := clawProgram_confuses oneWay hO hP hard
  have compiled (mode) := Sizes.eventually_compile (K := fun k => (Str k × Str k) × Str k) (a := fun n => n + 1)
    (fun n k _ => clawProgram P mode n k) (by unfold clawProgram pairOfPermutations clawLength; efficient) (by ptime) (by ptime)
    (by unfold clawLength; ptime)
  obtain ⟨d, secure, compiled, fits⟩ := (secure.and ((eventually_all.2 compiled).and
    (Sizes.eventually_le (f := fun p => clawLength p.1) (by unfold clawLength; ptime)))).exists
  obtain ⟨S, exceeds⟩ := Sizes.exists_exceed d
  choose C efficient runs using fun mode => compiled mode S exceeds (fun _ => 0) (by ptime) Nat.zero_le
  exact exists_dualModeClawFree O C efficient runs (fun n => fits S exceeds n n le_rfl)
    ((secure S exceeds).imp (.of_forall fun n _ _ h => h _ _ (runs false n) (runs true n)))

/-- **The sort: (iv) implies that the construction is secure.** -/
theorem construction_secure (oneWay : OneWayFunctionExists Subexponentially) (hO : O.Secure) (hP : P.Secure)
    (hard : HardInWorstCase collisionProblem) : ∀ᶠ d in atTop, ∀ S : Sizes, S.Exceed d → ∀ r, MayKeep r →
      ∀ (all : Compiled S (keeping P fun n => n)) (few : Compiled S (keeping P r)),
        IsLossyTrapdoorFunction (construction O all few) fun n => r n := by
  have secure := polynomially_of_settings
    (fun r n k size => O.Confuses size (keeping P (fun _ => r) n k) (keeping P (fun _ => n) n k))
    (fun _ _ _ _ _ _ _ _ h => h.mono) fun u r n k size setting =>
      have := hasGenerator oneWay.generatorExists
      confuses (obfuscator_hides hO) setting.fits _ _ fun F hF =>
        keeping_alike setting (permutations_hide hP) (noAttackerSolves hard setting.polynomial) hF
  filter_upwards [secure, Sizes.eventually_le (f := fun p => 2 * p.1) (by ptime)] with d secure fits S exceeds r hr all few
  exact isLossyTrapdoorFunction_construction O all few (fun n => fits S exceeds n n le_rfl) ((secure S exceeds r hr.isRoot).imp
    (.of_forall fun n _ _ h => (h _ _ (fun K => funext (few.computes n K)) fun K => funext (all.computes n K)).symm))

end LossyFunctions
