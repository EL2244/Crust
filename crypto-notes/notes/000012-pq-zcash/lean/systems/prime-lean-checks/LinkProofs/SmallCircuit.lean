import LinkProofs.LoadTest
import LinkProofs.RangesIdentities
import LinkProofs.ArchiveRows
import LinkProofs.FundsRows
import LinkProofs.FeeRows
import LinkProofs.AuthWalk
import LinkProofs.SpendRoot
namespace PrimeDesign.CircuitLink
open FundsRows in
theorem small_ok : ∀ p ∈ small, p.Sound := by
  simp only [small, List.forall_mem_cons]
  exact ⟨rangeStart_ok, rangeJoin_ok, rangeOpen_ok, rangeEmpty_ok, rangeSub_ok, fileOpen_ok, fileNext_ok, clearJoin_ok, noteStart_ok, bindRow_ok, fileMember_ok, lvExtend_ok, spendAttach_ok,
    spendRoot_ok, outputAttach_ok, outputRoot_ok, actSum_ok, lift14_ok, lift18_ok, lift15_ok, lift11_ok, feeJoin_ok, feeStart_ok, authWalk_ok, authJoin_ok, close_ok,
    gather_ok, gather1_ok, id_ok, id_ok, id_ok, id_ok, id_ok, joinClose_ok, spendTwo_ok, payOld_ok, tickGather_ok, payTwoNew_ok, payTwoMix_ok, payTwoOld_ok, lvOpen_ok,
    lvCross_ok, shutRow_ok, fun _ h => by cases h⟩
theorem at_sound (i : Nat) : ∀ a ∈ (small[i]?).toList.map (·.go), App.Sound a := fun a ha => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  exact go_ok (small_ok p (List.mem_of_getElem? (Option.mem_toList.mp hp)))
end PrimeDesign.CircuitLink
