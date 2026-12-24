import LinkProofs.SignerVerifier
import LinkProofs.BlockMatrices
import LinkTest.LinkSteps
/-! From matrices to Signed. -/
namespace PrimeDesign.CircuitLink.HashSigner
theorem signed {ht} : Signs BlockMatrix.test (test ht) := fun A cv M P ⟨f, y⟩ t h r => by
  have s := BlockMatrix.blocks A M cv y f t r
  refine ⟨fun q u a ⟨b, c, d⟩ => d ▸ ⟨(s.2.2 q b a).1.1 c, fun e g => BlockMatrix.upper_ok (e ▸ t) (e ▸ r.2.2 q b a) c g⟩, fun p hp => ?_⟩
  rw [test, decide_eq_false (List.ne_nil_of_mem hp), Bool.false_or] at h
  obtain ⟨_, _, ⟨g, k⟩, _⟩ := sigP_ok (base_ok (f := f.only (ht f).1) ⟨s.1, fun r hr => let ⟨_, _, u⟩ := List.mem_flatMap.mp hr; s.2.1 r (List.mem_of_mem_drop (List.mem_of_mem_take u)), s.2.2⟩)
    _ _ (List.all_eq_true.mp h p hp)
  rw [val_dAt, val_dAt] at k
  exact ⟨g, fun z s => k _ fun q a b c => s q _ b ⟨a, c, rfl⟩⟩
end PrimeDesign.CircuitLink.HashSigner
#print axioms PrimeDesign.CircuitLink.HashSigner.signed
