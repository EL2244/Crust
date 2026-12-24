import ConstantNoise.Background.Parameters
import ConstantNoise.Definitions.Problems
import ConstantNoise.Programming.Routine

/-!
# Two reductions for rare events

An experiment is a randomized procedure that outputs a bit. The proof of security needs two facts about experiments
whose output is rarely 1, with a probability of the order α. If the two problems are hard, then the square root of
this probability moves only a little when uniform bits are replaced by noisy parities, and by less than √α when
uniform rows are replaced by syndromes. The solvers need about 1 / α runs of the experiment, and not 1 / α².
-/

noncomputable section
namespace ConstantNoise
open Complexity Parameters

/-- A run of the experiment `E` takes the time `T`, and at most 2^143 + 2^110 bits of memory. Its text may have 2^170 lines. This
is a generous allowance for code that is written out for each of 2^64 challenges, and the solvers pay for it in their cost. -/
def Experiment {X : Type} [Bits X] (T : ℕ) (E : X → Law Bool) : Prop := Procedure E ⟨T, 2 ^ 170, 2 ^ 110, 2 ^ 143⟩

/-- The probability that the experiment outputs 1 on an input drawn from `μ`. -/
def chance {X : Type} (E : X → Law Bool) (μ : Law X) : ℝ := μ.ex fun x => (E x).pr (· = true)

/-- M S + E, for a uniform S and a noise matrix E. -/
def noisyParities (M : KeyMatrix) : Law Body := (unif Secrets).bind fun S => noiseMatrix.map fun E => parities M S + E

/-- A uniform matrix with its noisy parities. -/
def lpnInput : Law (KeyMatrix × Body) := (unif KeyMatrix).bind fun M => (noisyParities M).map fun Z => (M, Z)

/-- A uniform matrix on top of the syndromes of uniform sets. -/
def honestKey : Law KeyMatrix := (unif (Fin n → Str k)).bind fun A => uniformSets.map (withSyndromes A)

/-- **The reduction from LPN**, in both directions. Its solver makes about 2^38 / α runs. -/
def ColumnsStayRare : Prop :=
  ¬ LPNSolvable 4352 (2 ^ (245.5 : ℝ)) (2 ^ 144) →
    ∀ (T : ℕ) (E : KeyMatrix × Body → Law Bool), Experiment T E → T ≤ 2 ^ 143 →
      ∀ α : ℝ, 1 / 2 ^ 107 ≤ α → α ≤ 1 → T ≤ 2 ^ 207 * α →
        (chance E (unif _) ≤ 0.236 ^ 2 * α → chance E lpnInput ≤ 0.256 ^ 2 * α) ∧
        (chance E lpnInput ≤ 1.001 ^ 2 * α → chance E (unif _) ≤ 1.021 ^ 2 * α)

/-- **The reduction from SD.** Its solver makes fewer than 2^39.7 / α runs, and spends 2^37.6 on preparing each. -/
def KeysStayRare : Prop :=
  ∀ U : ℕ, 1 ≤ U → U ≤ 2 ^ 7 → ¬ SDSolvable 1368000 4520 29 (U * 2 ^ (182.7 : ℝ)) (2 ^ 144) →
    ∀ (T : ℕ) (E : KeyMatrix → Law Bool), Experiment T E →
      ∀ α : ℝ, 1 / 2 ^ 105 ≤ α → α ≤ 1 → T + 210 * 10 ^ 9 ≤ U * 2 ^ 143 * α →
        chance E (unif _) ≤ 0.256 ^ 2 * α → chance E honestKey ≤ 0.998 ^ 2 * α

end ConstantNoise
