import Forms.MlKem
import Standards.Fips203.Kernel

/-! The condition under which a bounded SampleNTT is that of FIPS 203, and a seed that meets it. -/
namespace Agree.MlKem
open Standards Standards.Fips203

/-- The loop of Algorithm 7 ends within the 280 iterations of Appendix B. -/
def Ends [Fips202.Functions] (M : Bytes) : Prop := 256 ≤ (accepted M 280).length

/-- Each entry of the matrix is sampled within 280 iterations. -/
def AllEnd [ParameterSet] [Fips202.Functions] (ρ : 𝔹 32) : Prop :=
  ∀ i j : Fin k, Ends (ρ.toList ++ [BitVec.ofNat 8 j, BitVec.ofNat 8 i])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ends_zero (i j : Fin 4) : Ends (List.replicate 32 0 ++ [BitVec.ofNat 8 j, BitVec.ofNat 8 i]) := by
  rw [Ends, Kernel.accepted_eq, Fips202.SHAKE128, Fips202.Fast.KECCAK_eq]
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    decide +kernel

theorem allEnd_zero [P : ParameterSet] : AllEnd (.replicate 32 0) := fun i j => by
  have hk : k ≤ 4 := by have := P.range; grind
  rw [Vector.toList_replicate]
  exact ends_zero ⟨i, by omega⟩ ⟨j, by omega⟩

end Agree.MlKem
