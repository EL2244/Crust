import Validator.Validator
/-! The two literal words of the inner proofs are values of real BLAKE3: the chain id and the start word of the service. -/
set_option maxRecDepth 100000
open ReadStatement
example : pk0.l = (Cfg.chid ⟨1, 12⟩).l := by decide +kernel
example : (H ⟨1, 12⟩ 1043 [0]).l.map (·.toNat) = CompiledCircuits.ServiceTables.KA0 := by decide +kernel
