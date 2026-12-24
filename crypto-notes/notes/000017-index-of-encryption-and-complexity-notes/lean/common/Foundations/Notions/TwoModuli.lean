import Foundations.Notions.ObfuscationLevels

/-! # Size and chosen-ciphertext security at a single parameter -/

noncomputable section
namespace Notions
open Crypto Fin Filter Matrix

/-- Both lengths are bounded by `T`, and the map has a circuit with `T` gates. -/
def Algorithm.SizeAt {a b : ℕ → ℕ} (f : Algorithm a b) (n T : ℕ) : Prop := a n ≤ T ∧ b n ≤ T ∧ HasCircuit (f n) T

/-- Decryption is correct outside a fraction `1 / S` of the keys, and chosen-ciphertext security holds
at size `S`. -/
def StringEncryption.CCAAt {μ : ℕ → ℕ} (E : StringEncryption μ) (n S : ℕ) : Prop :=
  prob (fun ρ => ∃ m r, E.dec n (append ρ (E.ct n m ρ r)) ≠ append (1 : Bits (Fin 1)) m) ≤ 1 / S ∧
    ∀ σ M A, HasOracleCircuit M S → HasOracleCircuit A S → |E.accept n σ M A 0 - E.accept n σ M A 1| ≤ 1 / S

end Notions
