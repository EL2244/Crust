import VrfRefine.Primitives.Proof.Ascon
/-! # The public constants, and the calls beyond their sizes -/
namespace VrfRefine.Primitives
open Aeneas Aeneas.Std Result Rust vrf_primitives

theorem constants : Constants where
  streams := by unfold keccak8.STREAMS; rfl
  blocks := by unfold aes.PARALLEL_BLOCKS; rfl
  rounds := by unfold ascon.ROUNDS; rfl
  rotations := by unfold ascon.ROTATIONS; decide +kernel
theorem stop {α} {p : Prop} [Decidable p] (h : ¬ p) (f : Unit → Result α) : massert p >>= f = fail .assertionFailure := by
  rw [massert, if_neg h]; exact bind_tc_fail ..
theorem constant_fails (r : Usize) (h : 12 ≤ r.val) : ascon.round_constant r = fail .assertionFailure :=
  stop (by rw [constants.rounds]; scalar_tac) _
theorem sub_blocks_fails (s : Slice U128) (h : 8 < s.val.length) : aes.sub_blocks s = fail .assertionFailure :=
  stop (by rw [constants.blocks]; scalar_tac) _
theorem refuses : Refuses where
  finishWith _ _ _ h := stop (by scalar_tac) _
  parallel _ _ _ _ _ _ h := stop (by rw [constants.blocks]; scalar_tac) _
  round s k h := by simp only [U128.Insts.Vrf_primitivesAesBlock.round, sub_blocks_fails s h, bind_tc_fail]
  last s k h := by simp only [U128.Insts.Vrf_primitivesAesBlock.last_round, sub_blocks_fails s h, bind_tc_fail]
  constant := constant_fails
  addConstant _ _ s r h := by
    obtain ⟨a, b, c, d, e, rfl⟩ := five s
    simp only [ascon.State.add_constant, idx, bind_tc_ok, constant_fails r h, bind_tc_fail]
  fwd _ _ _ _ _ h := stop (by rw [constants.rounds]; scalar_tac) _
  back _ _ _ _ _ h := stop (by rw [constants.rounds]; scalar_tac) _
end VrfRefine.Primitives
