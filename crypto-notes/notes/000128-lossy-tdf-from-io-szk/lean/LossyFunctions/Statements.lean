import LossyFunctions.Construction
import Shared.Cryptography.Definitions.ZeroKnowledge

/-!
# Statements

The results of "Lossy trapdoor functions from obfuscation and worst-case hardness" against classical attackers.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter

/-- Some problem with a statistical zero-knowledge proof is hard in the worst case. -/
def SZKHard : Prop := ∃ A : PromiseProblem (List Bool), A.InSZK ∧ HardInWorstCase A

/-- Some lossy function, with or without a trapdoor, loses at least one bit. -/
def LossyFunctionExists : Prop := ∃ F, IsLossyFunction F fun n => n - 1

/-- The standing assumption: perfectly correct obfuscation and one-way functions, both subexponentially secure. -/
def Assumption : Prop := PerfectObfuscationExists Subexponentially ∧ OneWayFunctionExists Subexponentially

/-! ## The main theorem -/

/-- **Theorem 1.1.** Take any one-way function, obfuscator and permutable family, all subexponentially secure, with long
enough keys and enough padding. The construction is a lossy trapdoor function if and only if SZK is hard in the worst
case, and if and only if there is any lossy function at all. -/
def Main : Prop :=
  OneWayFunctionExists Subexponentially → ∀ (O : PerfectObfuscator) (P : PermutableFamily), O.Secure → P.Secure →
  ∃ d, ∀ S : Sizes, S.Exceed d → ∀ r, MayKeep r →
  ∀ (all : Compiled S (keeping P fun n => n)) (few : Compiled S (keeping P r)),
    let Secure := IsLossyTrapdoorFunction (construction O all few) fun n => r n
    (Secure ↔ SZKHard) ∧ (Secure ↔ LossyFunctionExists)

/-- Subexponentially secure one-way functions give a secure permutable family (Shmueli and Zhandry). -/
def PermutableFamilyExists : Prop := OneWayFunctionExists Subexponentially → ∃ P : PermutableFamily, P.Secure

/-- The other objects in the theorems exist too. The paper's number of kept bits is allowed, there are sizes as large as
one likes, and at all large enough sizes the programs can be compiled. -/
def ParametersExist : Prop :=
  (∀ ε : ℚ, 0 < ε → ε < 1 → MayKeep (kept ε)) ∧ (∀ d, ∃ S : Sizes, S.Exceed d) ∧
  ∀ P : PermutableFamily, ∃ d, ∀ S : Sizes, S.Exceed d →
    (∀ r : ℕ → ℕ, PolyTime r → Nonempty (Compiled S (keeping P r))) ∧
    Nonempty (Compiled S (droppingLastBit P)) ∧ Nonempty (Compiled S (pairOfPermutations P))

/-- With no assumption, there can be no lossy function unless SZK is hard. -/
def HardnessIsNecessary : Prop := LossyFunctionExists → SZKHard

/-- **Theorem 6.5.** Under the standing assumption, the following are equivalent. -/
def SixEquivalentStatements : Prop :=
  Assumption → List.TFAE [
    SZKHard,
    ∃ F, IsDualModeClawFree F,
    HardOnAverage collisionProblem,
    HardInWorstCase collisionProblem,
    ∀ ε : ℝ, 0 < ε → ∃ F, IsLossyTrapdoorFunction F fun n => (n : ℝ) ^ ε,
    LossyFunctionExists]

/-- Under the standing assumption, if SZK is hard in the worst case then it is hard on average. The hard problem is the
collision problem. -/
def WorstCaseToAverageCase : Prop :=
  collisionProblem.InSZK ∧ (Assumption → SZKHard → HardOnAverage collisionProblem)

/-! ## Hashing -/

/-- It is hard in the worst case to find a collision of a circuit that is regular and not one-to-one. -/
def RegularCollisionsHard : Prop := CollisionsHard fun f => ∃ d ≥ 2, Regular d f.run

/-- **Theorem 4.1,** and the remark before it. Under the standing assumption, either kind of worst-case hardness gives
collision-resistant hashing. -/
def Hashing : Prop := Assumption → RegularCollisionsHard ∨ SZKHard → CollisionResistantHashExists Polynomially

/-- It is hard to find a collision of the obfuscated program. -/
def ResistsCollisions (O : PerfectObfuscator) {S : Sizes} {a b : ℕ → ℕ} {program : Program a b}
    (C : Compiled S program) : Prop :=
  Polynomially fun n => CollisionResistant (O.publish C n) (O.run (S.size n) (a n) (b n))

/-- **Theorem 11.1.** With the ingredients of Theorem 1.1, each of three obfuscated programs is collision resistant if
and only if the circuits of its shape are hard in the worst case. -/
def SearchProblems : Prop :=
  OneWayFunctionExists Subexponentially → ∀ (O : PerfectObfuscator) (P : PermutableFamily), O.Secure → P.Secure →
  ∃ d, ∀ S : Sizes, S.Exceed d →
    (∀ ε : ℚ, 0 < ε → ε < 1 → ∀ C : Compiled S (keeping P (kept ε)), ResistsCollisions O C ↔ RegularCollisionsHard) ∧
    (∀ C : Compiled S (droppingLastBit P),
      ResistsCollisions O C ↔ CollisionsHard fun f => Regular 2 f.run ∧ f.1 = f.2.1 + 1) ∧
    (∀ C : Compiled S (pairOfPermutations P), ResistsCollisions O C ↔ ClawsHard)

end LossyFunctions
