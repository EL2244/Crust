import PermutablePRP.QuantumDefinitions
import PermutablePRP.Tests
import Shared.Quantum.Circuits.Indist

/-! # Quantum circuits as a class of tests -/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography Shared.Quantum

variable {gates : Set QGate}

/-- Quantum circuits over a universal set of gates. -/
def Tests.quantum (universal : Universal gates) (advice : Advice) : Tests where
  Has {X} _ D S := ∃ f : X → Law F2, HasQCirc gates advice f S ∧ D = fun x => (f x).pr (· = 1)
  between := by rintro X _ _ S ⟨f, -, rfl⟩ x; exact ⟨Law.pr_nonneg _ _, Law.pr_le_one _ _⟩
  mono := fun ⟨f, hf, eq⟩ le => ⟨f, hf.mono le, eq⟩
  comp := by rintro X Y _ _ _ g S t ⟨f, hf, rfl⟩ hg; exact ⟨_, hf.comp universal.contains hg, rfl⟩

theorem Tests.quantum_indist {universal : Universal gates} {advice : Advice} {X : Type} [Bits X] {S : ℕ} {ε : ℝ}
    {μ ν : Law X} : (quantum universal advice).Indist S ε μ ν ↔ QIndist gates advice S ε μ ν :=
  ⟨fun h f hf => h _ ⟨f, hf, rfl⟩, by rintro h _ ⟨f, hf, rfl⟩; exact h f hf⟩

end PermutablePRP
