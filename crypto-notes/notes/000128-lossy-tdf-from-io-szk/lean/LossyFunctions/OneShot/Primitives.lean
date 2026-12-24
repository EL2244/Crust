import LossyFunctions.OneShot.Definitions
import LossyFunctions.Hybrids.OneTest
import LossyFunctions.Background
import Shared.Quantum.Circuits.Indist

/-!
# What is built from a one-way function, against quantum attackers
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Shared.Quantum

/-- Some pseudorandom generator is subexponentially secure. -/
def QuantumModel.GeneratorExists (M : QuantumModel) : Prop :=
  ∃ G : ∀ n, Str n → Str n × Str n, Efficient G ∧ Subexponentially fun n => M.Indist (law (G n)) (unif _)

/-- With subexponential security, a permuted key hides whether it swaps. -/
def PermutableFamily.SecureAgainst (P : PermutableFamily) (M : QuantumModel) : Prop :=
  Subexponentially fun k S ε => ∀ m ≤ k, ∀ y y' : Str m, number y' = number y + 1 →
    M.Indist (law fun K => P.permute k m false (K, y, y')) (law fun K => P.permute k m true (K, y, y')) S ε

/-- A quantum test behind a classical circuit is a quantum test. -/
theorem QuantumModel.fools {M : QuantumModel} {X Z : Type} [Bits X] [Bits Z] {μ ν : Law X} {D : Z → Law F2} {S s : ℕ}
    {ε : ℝ} (h : M.Indist μ ν (S + 9 * s + 4 * len Z) ε) (hD : M.Runs D S) : Fools D s ε μ ν := fun _ hg =>
  h _ (HasQCirc.comp M.universal hD hg)

end LossyFunctions
