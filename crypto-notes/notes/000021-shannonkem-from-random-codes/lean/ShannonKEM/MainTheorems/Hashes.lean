import ShannonKEM.MainTheorems.Classical
import ShannonKEM.Specification.ShakeCircuit
import ShannonKEM.Statements.Hashes
/-!
# The specified hashes are small circuits
-/
noncomputable section
namespace ShannonKEM.KEM
open Sum Keccak Gates

theorem Bridge.circuit_of_program {In Out : Type} {f : Bits In → Bits Out} {n : ℕ}
    (h : ∃ M : Program Empty Empty Out In, Transform.IsCircuit M ∧ M.cost 1 ≤ n ∧ ∀ x m,
    M.run id x m = f x) : ∃ C : Circuit In Out, C.cost ≤ n ∧ C.eval = f := by
  obtain ⟨M, circuit, small, computes⟩ := h
  obtain ⟨E, gates, cost, run⟩ := Bridge.of_program M id
  exact ⟨⟨E, gates circuit⟩, cost.trans small, funext fun x => (run x).trans (computes x _)⟩

theorem Params.DecoderIsAdmissible.specified {P : Params} (h : P.DecoderIsAdmissible) (id : ℕ)
    (room : treeGates 0 (320 + P.ℓA * P.k) + 2 + (treeGates 512 (256 + 1856 + P.ℓB * (P.k + P.ℓA)) +
    2) + 512 ≤ P.digestGates) : P.HasSpecifiedImplementation id := by
  intro decode decodes
  have input {ι : Type} (i : ι) : Has (vec fun x : Bits ι => x) fun x => x i := .inl ⟨i, rfl⟩
  obtain ⟨pkh, small, computes⟩ := Bridge.circuit_of_program (f := P.specifiedPkh id) <|
    tree_circuit (inl 0) 512 19 id 0 _ (p := fun _ => 0) (fun _ => .const 0)
      (has_concat (has_bit fun i => input (inl i)) (has_flat fun j c => input (inr (j, c))))
  obtain ⟨digest, small', computes'⟩ := Bridge.circuit_of_program (f := P.specifiedDigest id) <|
    tree_circuit (inl 0) 448 24 id 512 _ (has_bit fun i => input (inl i)) <|
      has_concat (has_bit fun i => input (inr (inl i))) <|
      has_concat (has_bit fun i => input (inr (inr (inl i)))) <|
      has_concat (has_flat fun j r => input (inr (inr (inr (inl (j, inl r))))))
        (has_flat fun j r => input (inr (inr (inr (inl (j, inr r))))))
  have total := (Nat.add_le_add_right (Nat.add_le_add small small') 512).trans room
  have admissible (W T y μ decodable) := (h W T y).2 μ _ decodable (decodes W T y)
  exact ⟨{ decode, admissible, pkh, digest, small := total }, rfl, computes, computes'⟩

theorem specified_hashes : SpecifiedHashes :=
  ⟨(specified_decoder shannonKEM1 (by simp)).1.specified _ (by decide +kernel),
    (specified_decoder shannonKEM3 (by simp)).1.specified _ (by decide +kernel),
    (specified_decoder shannonKEM5 (by simp)).1.specified _ (by decide +kernel)⟩

end ShannonKEM.KEM
