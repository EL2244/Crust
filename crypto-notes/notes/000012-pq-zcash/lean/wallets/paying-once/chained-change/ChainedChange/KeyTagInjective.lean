import ChainedChange.KeyedPaymentBounds
/-! The rule's calls lie in the domain that bytesQuad encodes injectively (premise Tg B), provided every seed carries a ledger tag (kC_tg), so a failure of NC on them is a BLAKE3 collision or a preimage of 0. -/
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.LineRules List
variable {W : Type} [DecidableEq W] {o : Ops W}
theorem kC_tg {R : Kr W} {au q x} (h : ∀ s ∈ x.sds, ledgerTag s.1) : Tg (kC o R au q x) := by
  have a : ∀ y s, Tg (upTC o y s) := fun y s => by induction s with | nil => exact Tg_nil | cons _ _ ih => exact Tg_pair ih
  have b : ∀ y s, Tg (rollIC o y s) := fun y s => by induction s with | nil => exact Tg_nil | cons _ _ ih => exact Tg_pair ih
  have c : ∀ r j, Tg (jC o r j) := fun r j => by induction j with | «at» => exact Tg_nil | nd _ _ u v => exact Tg_pair (Tg_app.2 ⟨u, v⟩)
  refine Tg_app.2 ⟨?_, Tg_flat fun _ y m => let ⟨s, u, v⟩ := mem_flatMap.1 m; Tg_pair (Tg_pair Tg_nil (h s u)) (by decide) y v⟩
  unfold hlC cgC moC padC rcmC evC
  repeat' first | exact a _ _ | exact b _ _ | exact c _ _ | exact Tg_nil | exact Tg_map | refine Tg_pair ?_ | refine Tg_app.2 ⟨?_, ?_⟩ | refine Tg_flat fun _ => ?_
end LedgerRules.Safe
#print axioms LedgerRules.Safe.kC_tg
