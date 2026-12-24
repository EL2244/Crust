import QuantumIdealCipher.SymbolicExecution
import QuantumIdealCipher.Chains
import QuantumIdealCipher.Programs
import QuantumIdealCipher.Indifferentiability
import QuantumIdealCipher.Gates
import QuantumIdealCipher.Composition
import QuantumIdealCipher.Equivalence
import QuantumIdealCipher.Sanity

/-! # Random oracles and ideal ciphers are equivalent against quantum attackers

Every statement of `Statements.lean`, with its proof. -/

namespace QuantumIdealCipher

example : SymbolicExecution := symbolic_execution

example : FeistelIndifferentiable := feistel_indifferentiable
example : FeistelEfficient := feistel_efficient
example : FeistelUniversal := feistel_universal
example : FeistelStronglyIndifferentiable := feistel_strongly_indifferentiable

example : FeistelPreservesSecurity := feistel_preserves_security
example : EfficientComposition := efficient_composition
example : Composition := composition

example : ModelsEquivalent := models_equivalent
example : EquivalentInGames := equivalent_in_games

example : EvenMansourIndifferentiable := even_mansour_indifferentiable
example : EvenMansourEfficient := even_mansour_efficient

end QuantumIdealCipher
