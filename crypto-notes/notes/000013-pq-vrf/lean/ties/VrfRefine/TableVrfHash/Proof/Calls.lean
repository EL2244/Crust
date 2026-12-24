import VrfRefine.TableVrfHash.Proof.Lanes
import VrfRefine.TableVrfHash.Proof.Hasher
/-! # The calls of hash.rs, for any word -/
namespace VrfRefine.TableVrfHash
open Aeneas Aeneas.Std Result Aeneas.Std.WP Rust table_vrf_hash Vrf.Hash
open Common (Bytes)
open TableVrf (spell lane lane_val)

def one : Reading single Unit where
  get _ x := x
  all x := x
  splat _ := rfl
  get_all _ _ := rfl
  compress h b := spec_mono (single_spec h b) fun y hy _ => by simpa using hy
def wide : Reading node.Lanes.Insts.Table_vrfSha256Word (Fin 16) where
  get i x := x.val[i.val]!
  all := Array.repeat 16#usize
  splat _ := rfl
  get_all i x := by rw [Array.repeat_val, getElem!_pos _ _ (by simp), List.getElem_replicate]
  compress h b := spec_mono (lanes_spec h b) fun y hy i => by
    have := single_spec (lane h i) (lane b i)
    rw [hy i i.2, spec_ok] at this
    simpa only [lane_val] using this
variable {W ι : Type} {inst : sha256.Word W} (R : Reading inst ι)
/-- In each lane, y is the digest of the words l. -/
def Digest (y : Array W 8#usize) (l : List W) : Prop :=
  ∀ i, spell (y.val.map (R.get i)) = Sha256.sha256 (spell (l.map (R.get i)))
theorem begin_spec (x : U32) : hash.begin inst x ⦃ s => Holds R s [R.all x] ⦄ := by
  unfold hash.begin
  simp only [R.splat, bind_tc_ok]
  exact spec_bind (new_spec R) fun _ h => push_spec h _ (by simp)
theorem half_spec (c : core.marker.Copy W) (a : Array W 8#usize) : hash.first_half c a ⦃ y => y.val = a.val.take 4 ⦄ := by
  unfold hash.first_half
  step*
  simpa [*] using (TableVrf.take_four a.val 0 (by simp)).symm
theorem chain_end_spec (s : Array U32 8#usize) (c : W) :
    hash.any_chain_end inst s c ⦃ y => Digest R y ([R.all hash.SECRET] ++ s.val.map R.all ++ [c]) ⦄ := by
  unfold hash.any_chain_end
  simp only [lift, bind_tc_ok]
  refine spec_bind (begin_spec R _) fun _ h => spec_bind (shared_spec h _ (by simp)) fun _ h =>
    spec_bind (push_spec h _ (by simp)) fun _ h => spec_bind (finish_spec h (by simp)) fun _ h => (spec_ok _).2 ?_
  simp only [to_slice_val] at h; exact h
theorem step_spec (x : Array W 8#usize) : hash.any_step inst x ⦃ y => Digest R y ([R.all hash.STEP] ++ x.val) ⦄ := by
  unfold hash.any_step
  simp only [lift, bind_tc_ok]
  refine spec_bind (begin_spec R _) fun _ h => spec_bind (absorb_spec h _ (by simp)) fun _ h =>
    spec_bind (finish_spec h (by simp)) fun _ h => (spec_ok _).2 ?_
  simp only [to_slice_val] at h; exact h
theorem leaf_spec (t : Array U32 4#usize) (c : W) (x : Array W 4#usize) :
    hash.any_leaf inst t c x ⦃ y => Digest R y ([R.all hash.LEAF] ++ t.val.map R.all ++ [c] ++ x.val) ⦄ := by
  unfold hash.any_leaf
  simp only [lift, bind_tc_ok]
  refine spec_bind (begin_spec R _) fun _ h => spec_bind (shared_spec h _ (by simp)) fun _ h =>
    spec_bind (push_spec h _ (by simp)) fun _ h => spec_bind (absorb_spec h _ (by simp)) fun _ h =>
    spec_bind (finish_spec h (by simp)) fun _ h => (spec_ok _).2 ?_
  simp only [to_slice_val] at h; exact h
theorem parent_spec (l r : Array W 8#usize) :
    hash.any_parent inst l r ⦃ y => Digest R y ([R.all hash.PARENT] ++ l.val ++ r.val) ⦄ := by
  unfold hash.any_parent
  simp only [lift, bind_tc_ok]
  refine spec_bind (begin_spec R _) fun _ h => spec_bind (absorb_spec h _ (by simp)) fun _ h =>
    spec_bind (absorb_spec h _ (by simp)) fun _ h => spec_bind (finish_spec h (by simp)) fun _ h => (spec_ok _).2 ?_
  simp only [to_slice_val] at h; exact h
theorem split_be (v : U64) : sha256.split_u64 v ⦃ a => spell a.val = be 8 v.val ⦄ :=
  spec_mono (split_spec v) fun a ⟨_, _, e, h1, h2⟩ => by rw [e, TableVrf.spell_cons, spell_one, h1, h2, be_mod, be_eight]
theorem opening_spec (r : Array U32 8#usize) (c : U32) (j : W) (x : Array W 8#usize) (n : U64) :
    hash.begin_chain_output inst r c j x n ⦃ s => ∃ a : Array U32 2#usize, spell a.val = be 8 n.val ∧
      Holds R s ([R.all hash.OUTPUT] ++ r.val.map R.all ++ [R.all c] ++ [j] ++ x.val ++ a.val.map R.all) ⦄ := by
  unfold hash.begin_chain_output
  simp only [lift, bind_tc_ok, R.splat]
  refine spec_bind (begin_spec R _) fun _ h => spec_bind (shared_spec h _ (by simp)) fun _ h =>
    spec_bind (push_spec h _ (by simp)) fun _ h => spec_bind (push_spec h _ (by simp)) fun _ h =>
    spec_bind (absorb_spec h _ (by simp)) fun _ h => spec_bind (split_be n) fun a e =>
    spec_mono (shared_spec h _ (by simp)) fun _ h => ⟨a, e, ?_⟩
  simp only [to_slice_val] at h; exact h
theorem draws_spec (r a : Array U32 8#usize) (c : U32) (j : W) (x : Array W 8#usize) :
    hash.any_draws inst r a c j x ⦃ d => ∃ n : Array U32 2#usize, spell n.val = be 8 84 ∧ ∀ v e b,
      hash.any_draw inst d v e b ⦃ y => Digest R y ([R.all hash.OUTPUT] ++ r.val.map R.all ++ [R.all c] ++ [j] ++ x.val ++
        n.val.map R.all ++ a.val.map R.all ++ (List.replicate 3 0#u32).map R.all ++ [R.all (.cast_fromBool .U32 v)] ++ [e] ++ b.val) ⦄ ⦄ := by
  unfold hash.any_draws hash.any_draw
  simp only [lift, bind_tc_ok, R.splat]
  refine spec_bind (opening_spec R ..) fun _ ⟨n, e, h⟩ => spec_bind (shared_spec h _ (by simp)) fun _ h =>
    spec_mono (shared_spec h _ (by simp)) fun _ h => ⟨n, by rw [e, hash.DRAW_BYTES]; rfl, fun v e b =>
    spec_bind (push_spec h _ (by simp)) fun _ h => spec_bind (push_spec h _ (by simp)) fun _ h =>
    spec_bind (absorb_spec h _ (by simp)) fun _ h => spec_bind (finish_spec h (by simp)) fun _ h => (spec_ok _).2 ?_⟩
  simp only [to_slice_val, Array.repeat_val] at h; exact h
end VrfRefine.TableVrfHash
