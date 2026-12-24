import PathHiding.Machines.FromObfuscation
import PathHiding.Statements.Machines

/-!
# SXiO on a Turing machine is a compressing obfuscator

A machine has circuits of nearly linear size, so an exponent below 1 for its time gives an exponent below 1 for the work.
-/

namespace PathHiding
open Cryptography

theorem machine_sxio_is_compressing : MachineSXiOIsCompressing := fun h => h.sxioExists.compressingObfuscatorExists

theorem machine_sxio_from_obfuscation : MachineSXiOFromObfuscation :=
  fun h => (LogInputObfuscationExists.of_obfuscation h).machineSXiOExists

end PathHiding
