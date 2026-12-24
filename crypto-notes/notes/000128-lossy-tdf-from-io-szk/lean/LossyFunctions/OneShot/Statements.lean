import LossyFunctions.OneShot.Definitions
import Shared.Cryptography.Definitions.ZeroKnowledge

/-!
# Statements about one-shot signatures

Each statement holds for every set of gates that contains NOT, CNOT, Toffoli and Hadamard, and for both kinds of advice,
with the same attackers in hypothesis and conclusion.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography

namespace QuantumModel
variable (M : QuantumModel)

/-- Perfectly correct obfuscation and one-way functions, both subexponentially secure against quantum attackers. -/
def Assumption : Prop := (∃ O : PerfectObfuscator, O.SecureAgainst M) ∧ M.OneWayFunctionExists

/-- Some problem with a statistical zero-knowledge proof is hard in the worst case for quantum circuits. -/
def SZKHard : Prop := ∃ A : PromiseProblem (List Bool), A.InSZK ∧ M.HardInWorstCase A

/-- Some lossy function loses at least one bit, and quantum attackers do not notice. -/
def LossyFunctionExists : Prop :=
  ∃ F, IsLossyFunction F (fun n => n - 1) ∧ Polynomially fun n => M.Indist (F n).injective (F n).lossy

/-- There are one-shot signatures for messages of any polynomial length. -/
def OneShotSignaturesExist : Prop :=
  ∀ l : ℕ → ℕ, PolyTime l → ∃ E : ∀ n, OneShotScheme (l n), IsOneShotSignature E M

end QuantumModel

/-- **Corollary 4.2.** Worst-case hardness of SZK can take the place of learning with errors in one-shot signatures. -/
def OneShotSignatures : Prop := ∀ M : QuantumModel, M.Assumption → M.SZKHard → M.OneShotSignaturesExist

/-- So can any lossy function. Shmueli and Zhandry asked for a generic primitive that would do. -/
def AnyLossyFunctionSuffices : Prop :=
  ∀ M : QuantumModel, M.Assumption → M.LossyFunctionExists → M.OneShotSignaturesExist

end LossyFunctions
