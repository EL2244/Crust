import ShannonKEM.Quantum.Games.Stages
/-!
# Rough bounds on the parameters

All that the arguments about queries need to know about the three parameter sets.
-/
namespace ShannonKEM.KEM.Chain
variable {L : QuantumLevel}

structure Sizes (P : Params) : Prop where
  chain : NeZero P.κ
  short : P.κ ≤ 2 ^ 13
  le_m : 144 ≤ P.m
  m_le : P.m ≤ 264
  key : P.keyLength ≤ 1088
  weight : 8 ≤ P.t
  recipient : P.ℓA * P.t ≤ 2 ^ 32
  sender : P.ℓB * P.t ≤ 2 ^ 32
  row : P.k + P.ℓA ≤ 2 ^ 24
  slots : P.slots ≤ 2 ^ 24

theorem sizes (hL : L.IsSpecified) : Sizes L.params := by
  rcases hL with rfl | rfl | rfl <;> refine ⟨⟨?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem hashGates_le_cost (hL : L.IsSpecified) (k) : hashGates ≤ L.queries.cost k := by
  rcases hL with rfl | rfl | rfl <;> cases k <;> decide

end ShannonKEM.KEM.Chain
