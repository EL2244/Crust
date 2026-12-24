import VrfRefine.Primitives.Proof.Ascon
import Vrf.Math.Ascon.Degree
/-! # A known answer for Ascon, and the derived clones -/
namespace VrfRefine.Primitives
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust vrf_primitives Vrf.Ascon

theorem asconVector : AsconVector := by
  obtain ⟨t, e, ht⟩ := spec_imp_exists (fwd_run words
    (.make 5#usize [0x0000080100cc0002#u64, 0#u64, 0#u64, 0#u64, 0#u64]) 0#usize 12#usize (by simp))
  rw [AsconVector, e]
  refine congrArg ok (lanes_inj (ht.trans ?_))
  rw [lanes_make, lanes_make, chiFwd_bits]
  exact (perm_eq _).symm.trans vector

theorem clone_array {B n} (C : core.clone.Clone B) (x : Array B n) (h : ∀ b, C.clone b = ok b) :
    core.array.CloneArray.clone C x = ok x := by
  obtain ⟨y, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec C x fun b _ => h b)
  exact e
theorem clones : Clones where
  states _ := rfl
  sums _ := rfl
  keys _ _ C x h := by simp [aes.Aes.Insts.CoreCloneClone.clone, clone_array C x h]
  lanes _ C x h := by simp [ascon.State.Insts.CoreCloneClone.clone, clone_array C x h]
  portableKeys _ x := by simp [aes.Aes.Insts.CoreCloneClone.clone, clone_array core.clone.CloneU128 x fun _ => rfl]
  words x := by simp [ascon.State.Insts.CoreCloneClone.clone, clone_array core.clone.CloneU64 x fun _ => rfl]
end VrfRefine.Primitives
