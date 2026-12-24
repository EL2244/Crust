import VrfRefine.Rotatable.Statement.Constants
import Rust.Std.SpecFuns
/-! The values of the constants, the accessors and the copies. -/
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result Rust rotatable_vrf
theorem shifted (k : Usize) (m : ℕ) (e : k.val = m) (h : m < 32) : (1#usize <<< k : Result Usize) ⦃ n => n.val = 2 ^ m ⦄ := by
  have b : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  step as ⟨n, p, _⟩
  have : 2 ^ m < Usize.size := by
    rw [Usize.size, Usize.numBits]; exact Nat.pow_lt_pow_right (by omega) (by simp; omega)
  rw [p, e, Nat.one_shiftLeft, Nat.mod_eq_of_lt this]
theorem sizes_hold : Sizes := by
  refine ⟨by simp [global_simps], by simp [global_simps], by simp [global_simps], ?_, ?_⟩
  · unfold rotation.Rotation.MIN_SHARD list.rows.MIN_LOG_ROWS; exact shifted _ 15 rfl (by omega)
  · unfold rotation.Rotation.MAX_SHARD rotation.MAX_LOG_ROWS; exact shifted _ 20 rfl (by omega)
theorem accessors : Accessors := fun pk => ⟨rfl, by
  have : (pk.seed &&& 1#u128 = 0#u128) ↔ pk.seed.val % 2 = 0 := by
    rw [UScalar.eq_equiv, UScalar.val_and]; simp [Nat.and_one_is_mod]
  simp only [keys.PublicKey.parity, lift, bind_tc_ok, this]
  split <;> rfl⟩
theorem vec_copies {T : Type} (I : core.clone.Clone T) (h : ∀ x, I.clone x = ok x) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone I v = ok v := by
  obtain ⟨s', e, u⟩ := WP.spec_imp_exists (Slice.clone_spec (clone := I.clone) (s := v.slice) fun x _ => h x)
  simp [alloc.vec.CloneVec.clone, e, ← u]
theorem proof_copies (a) : vole.proof.Proof.Insts.CoreCloneClone.clone a = ok a := by
  have w := vec_copies (core.clone.CloneallocvecVec core.clone.CloneU64) (vec_copies core.clone.CloneU64 fun _ => rfl)
  have f := vec_copies arch.poly.Gf128.Insts.CoreCloneClone fun _ => rfl
  have s := vec_copies core.clone.CloneU128 fun _ => rfl
  have c := vec_copies (core.clone.CloneArray 32#usize core.clone.CloneU8) array_clone
  simp only [vole.proof.Proof.Insts.CoreCloneClone.clone, vole.proof.Shape.Insts.CoreCloneClone.clone, w, f, s, c, lift, bind_tc_ok,
    core.clone.impls.CloneU128.clone, core.clone.impls.CloneU32.clone]
theorem copies : Copies := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun a => ?_, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · simp only [keys.PublicKey.Insts.CoreCloneClone.clone, ascon.KeySize.Insts.CoreCloneClone.clone,
      field.gf320.Gf320.Insts.CoreCloneClone.clone, keys.Affine.Insts.CoreCloneClone.clone, lift, bind_tc_ok,
      core.clone.impls.CloneU128.clone]
  · simp only [direct.KeyProof.Insts.CoreCloneClone.clone, proof_copies, bind_tc_ok]
  · simp only [direct.DirectProof.Insts.CoreCloneClone.clone, proof_copies,
      vec_copies keys.Label.Insts.CoreCloneClone fun _ => rfl, bind_tc_ok]
  · simp only [rotation.RotationProof.Insts.CoreCloneClone.clone, proof_copies, bind_tc_ok]
theorem constants : Constants := ⟨sizes_hold, accessors, copies⟩
end VrfRefine.Rotatable
