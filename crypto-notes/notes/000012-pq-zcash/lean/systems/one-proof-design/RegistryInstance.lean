import JudgeInstance
import SealedCellLedger.PaidChainInstance
/-! The toy registry meets the conditions on registries in axK and mean_step. -/
namespace OneProof.Toy
open TowerProofs BlakeCipher SlotProgramsModel ModelParams SealedCell SealedCell.Paid
theorem auto_ok (key) : registry.auto.OK ∧ Fit (hp fd fd_inj key) (cfg [] 2) registry.auto ∧ ∀ f, registry.WT f :=
  have h := hyp (fun _ _ _ _ => .ret default) (·.1) (fun _ _ _ _ => True) key (fun _ => Paid.P) 0
  ⟨registry.auto_ok h.ws, h.fit, h.wt⟩
/-- mean_step applies to the step that lists the cell of a payment. -/
theorem listed : registry.Mean (cfg [] 2) 0 [ev Paid.E agg] Paid.E Paid.Q :=
  have ⟨o, _, t⟩ := auto_ok fun _ => Leaf.Z
  have e : agg = ("agg", aggM [] (ev Paid.E d.Q)) := rfl
  Regy.mean_step (Kid := fun _ _ => False) o (fun _ _ _ => id) inj nofun (fun _ => id) (t 0)
    ⟨Leaf.Z, [[_]], rfl, rfl, List.forall_mem_singleton.2 ⟨_, rfl, [], _, rfl, ⟨e ▸ inQ 4 _ (.head _), e ▸ rfl⟩, obj⟩⟩
#print axioms auto_ok
#print axioms listed
end OneProof.Toy
