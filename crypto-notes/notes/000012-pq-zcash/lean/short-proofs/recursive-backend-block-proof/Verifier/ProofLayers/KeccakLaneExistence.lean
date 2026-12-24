import Verifier.ProofLayers.KeccakBatchSoundness
/-! Every 1,600 bits have lanes, so the clause on calls in Wit and Goal applies to every state. -/
namespace TerminalVerifier.KeccakLayerWeights
theorem lanes_ex (x) : ∃ l, l.length = 25 ∧ lanes x l :=
  ⟨(List.range 25).map fun j => (BitVec.ofBoolListLE (List.ofFn fun z : Fin 64 => bo (x (64 * j + z)))).cast List.length_ofFn, by simp, fun j a z b => by
    rw [TowerProofs.KeccakPerm.gm _ a, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem _ _ (by rwa [List.length_ofFn]), List.getElem_ofFn]⟩
end TerminalVerifier.KeccakLayerWeights
#print axioms TerminalVerifier.KeccakLayerWeights.lanes_ex
