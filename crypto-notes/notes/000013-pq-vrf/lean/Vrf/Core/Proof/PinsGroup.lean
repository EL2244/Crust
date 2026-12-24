import Vrf.Core.Proof.PinsBase
import Vrf.Core.Statement.PinsGroup
/-! # Pins on rings and committees -/
noncomputable section
namespace Vrf.Core.Pins
open Classical Common Quantum
set_option maxHeartbeats 4000000

theorem members : Members := by
  unfold Members; refine_ands
  all_goals play [Ring.gaps, Ring.forges, Ring.frames, Ring.check]
theorem quorums : Quorums := by
  unfold Quorums; refine_ands
  all_goals play [ncard3, Fin.forall_fin_succ, Fin.exists_fin_succ, Threshold.atLeast, Threshold.honestAtLeast, Threshold.adaptive, Threshold.static, Threshold.State.Held]
theorem committee : Committee := by
  unfold Committee; refine_ands
  all_goals play [ncard3, Fin.forall_fin_succ, Fin.exists_fin_succ, Threshold.adaptive, Threshold.State.Held, Threshold.unkeyed, Threshold.differs, Threshold.mutes,
    Threshold.stalls, Threshold.lies, Threshold.parts]
end Vrf.Core.Pins
