import PrunedLedger.TinyAdversary
import PrunedLedger.OneSideBox
namespace PrunedLedger.LedgerResults
open Hide M ToyReleases
/-- an Eo plan of a shared account, Corrupt, view, two releases, one nullifier listed twice, an address, an opening, a cache key and a credit -/
def freeAdv : Adv1 2 := .move ((depositPair 7).move true) fun _ => .move (.corrupt 1) fun _ => .move (.view 0) fun _ =>
  .move (.release 0 [] 0 1) fun _ => .move (.release 0 [] 0 2) fun _ => .move (.list 1 3 (.out 0 0) 1) fun _ =>
  .move (.list 1 3 (.out 0 0) 1) fun _ => .move (.address 0 1) fun _ => .move (.opn (.out 0 0)) fun _ =>
  .move (.cache 1 3 (.out 0 0)) fun _ => .move (.credit 1 3 (.out 0 0) []) fun _ => .out ⟨[], [], [(.it, [0, 0])], [], []⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem freeAdv_small : Small (play PR Z (freeAdv.run PR ToyReleases.T ToySizeRuns.S 1 .init)) 999999 := by repeat sstep
/-- the premises of privacy_free_side are met with Q = Z = 1000000 -/
theorem privacy_free_side_example {N} : freeAdv.Free [] ∧ let p := ideal (play PR Z (freeAdv.run PR ToyReleases.T ToySizeRuns.S 1 .init)) .init
    Bounded N 1000000 1000000 p (fun _ => none) ∧ Counted N 1000000 p fun _ => none :=
  ⟨⟨⟨7, nofun, rfl⟩, by simp [Adv1.Free, Plain]⟩, small_bounded _ _ freeAdv_small⟩
end PrunedLedger.LedgerResults
