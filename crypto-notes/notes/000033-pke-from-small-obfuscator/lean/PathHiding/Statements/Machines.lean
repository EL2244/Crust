import PathHiding.Definitions.MachineObfuscators

/-!
# Steps of a machine in place of gates

Theorem 1.1 measures the work of an obfuscator in gates. SXiO was defined by the running time of a Turing
machine. That form is covered too, since a machine is simulated by a circuit of nearly linear size.
-/

noncomputable section
namespace PathHiding
open Cryptography

/-- SXiO on a Turing machine is a special case of the hypothesis of Theorem 1.1. -/
def MachineSXiOIsCompressing : Prop := MachineSXiOExists Polynomially → CompressingObfuscatorExists Polynomially

/-- A test of the definition: ordinary error-free indistinguishability obfuscation meets it. -/
def MachineSXiOFromObfuscation : Prop := PerfectObfuscationExists Polynomially → MachineSXiOExists Polynomially

end PathHiding
