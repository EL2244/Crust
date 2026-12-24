import VrfRefine.TableVrfHash.Proof.Calls
/-! # The words that each call hashes spell the model's point -/
namespace VrfRefine.TableVrfHash
open Aeneas Aeneas.Std Result Aeneas.Std.WP Rust table_vrf_hash Vrf.Hash
open Common (Bytes)
open TableVrf
attribute [local irreducible] Sha256.sha256
theorem labels : hash.SALT.val = 1 ∧ hash.SECRET.val = 2 ∧ hash.STEP.val = 3 ∧ hash.LEAF.val = 4 ∧ hash.PARENT.val = 5 ∧
    hash.OUTPUT.val = 6 := by simp [hash.SALT, hash.SECRET, hash.STEP, hash.LEAF, hash.PARENT, hash.OUTPUT]
theorem one_map (i) (l : List U32) : l.map (one.get i) = l := List.map_id l
theorem one_get (i) (x : U32) : one.get i x = x := rfl
theorem wide_map {n : Usize} (i : Fin 16) (a : Wide n) : a.val.map (wide.get i) = (lane a i).val := (lane_val a i).symm
theorem wide_get (i : Fin 16) (x : node.Lanes) : wide.get i x = x.val[i.val]! := rfl
theorem digest_full {y : Words 8#usize} {m m' : Bytes} (h : spell y.val = Sha256.sha256 m) (e : m = m') :
    full y = fix 32 (Sha256.sha256 m') := by rw [full, h, e]
theorem cut_full {y : Words 4#usize} {a : Words 8#usize} (h : y.val = a.val.take 4) : half y = cut 16 (full a) := by
  funext i
  simp only [half, full, cut, fix, h, spell_take, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt i.2, Fin.val_castLE]
theorem cut_lane {y : Wide 4#usize} {a : Wide 8#usize} (h : y.val = a.val.take 4) (i : ℕ) :
    half (lane y i) = cut 16 (full (lane a i)) := cut_full (by rw [lane_val, lane_val, h, List.map_take])
/-- Both sides are the same string of parts. -/
macro "spelled" : tactic => `(tactic| simp only [List.map_append, List.map_singleton, Reading.map_all, Reading.get_all] <;> simp only [one_map,
  one_get, wide_map, wide_get, spell_append, spell_one, labels, Point.bytes, ofFn_full, ofFn_half, index_val, to_slice_val])
theorem chain_end_one (s c) : hash.chain_end s c ⦃ y => full y = onChains sha (.secret (full s) (index c)) ⦄ :=
  spec_mono (chain_end_spec one s c) fun _ h => digest_full (one_map () _ ▸ h ()) (by spelled)
theorem chain_end_wide (s c) : hash.chain_end_lanes s c ⦃ y =>
    ∀ i < 16, full (lane y i) = onChains sha (.secret (full s) (index c.val[i]!)) ⦄ :=
  spec_mono (chain_end_spec wide s c) fun _ h i hi => digest_full (wide_map ⟨i, hi⟩ _ ▸ h ⟨i, hi⟩) (by spelled)
theorem draw_bytes {r a x b : Words 8#usize} {c j e : U32} {n : List U32} (hn : spell n = be 8 84) (v : Bool) :
    be 4 6 ++ spell r.val ++ be 4 c.val ++ be 4 j.val ++ spell x.val ++ spell n ++ spell a.val ++ spell (List.replicate 3 0#u32) ++
      be 4 (UScalar.cast_fromBool .U32 v).val ++ be 4 e.val ++ spell b.val =
    Lottery.bytes (.output (full r) (index c) (index j) (full x) ⟨full a, v, index e, full b⟩) := by
  simp only [Lottery.bytes, Lottery.Draw.bytes, Point.bytes, ofFn_full, index_val, hn, List.length_append, spell_length, be_length,
    Array.property, UScalar.cast_fromBool_val_eq, List.append_assoc]
  rfl
theorem computes : Computes sha crate where
  salt s := by
    show hash.salt s ⦃ _ ⦄
    unfold hash.salt
    simp only [lift, bind_tc_ok]
    refine spec_bind (begin_spec one _) fun _ h => spec_bind (absorb_spec h _ (by simp)) fun _ h =>
      spec_bind (finish_spec h (by simp)) fun a h => spec_mono (half_spec _ a) fun _ e => ?_
    rw [cut_full e, digest_full (one_map () _ ▸ h ()) (m' := Point.bytes (a := 32) (b := 32) (.salt (full s))) (by spelled)]; rfl
  chainEnd := chain_end_one
  chainEnds := chain_end_wide
  secret s c := spec_bind (chain_end_one s c) fun a h => spec_mono (half_spec _ a) fun _ e => by rw [cut_full e, h]
  secrets s c := spec_bind (chain_end_wide s c) fun a h => spec_mono (half_spec _ a) fun _ e i hi => by rw [cut_lane e, h i hi]
  step x := spec_mono (step_spec one x) fun _ h => digest_full (one_map () _ ▸ h ()) (by spelled)
  steps x := spec_mono (step_spec wide x) fun _ h i hi => digest_full (wide_map ⟨i, hi⟩ _ ▸ h ⟨i, hi⟩) (by spelled)
  leaf t c x := spec_mono (leaf_spec one t c x) fun _ h => digest_full (one_map () _ ▸ h ()) (by spelled)
  leaves t c x := spec_mono (leaf_spec wide t c x) fun _ h i hi => digest_full (wide_map ⟨i, hi⟩ _ ▸ h ⟨i, hi⟩) (by spelled)
  parent l r := spec_mono (parent_spec one l r) fun _ h => digest_full (one_map () _ ▸ h ()) (by spelled)
  parents l r := spec_mono (parent_spec wide l r) fun _ h i hi => digest_full (wide_map ⟨i, hi⟩ _ ▸ h ⟨i, hi⟩) (by spelled)
  tableOutput t r c x m := by
    show hash.table_output t r c x m ⦃ _ ⦄
    unfold hash.table_output
    simp only [lift, bind_tc_ok]
    refine spec_bind (begin_spec one _) fun _ h => spec_bind (absorb_spec h _ (by simp)) fun _ h =>
      spec_bind (absorb_spec h _ (by simp)) fun _ h => spec_bind (push_spec h _ (by simp)) fun _ h =>
      spec_bind (push_spec h _ (by simp)) fun _ h => spec_bind (absorb_spec h _ (by simp)) fun _ h =>
      spec_bind (split_be _) fun a e => spec_bind (absorb_spec h _ (by simp)) fun _ h =>
      spec_bind (finish_with_spec h (by simp) m) fun _ h => (spec_ok _).2 (digest_full (one_map () _ ▸ h ()) ?_)
    spelled
    rw [e, usize_cast_u64, Slice.len_val, bytes_length, List.ofFn_fin_append, ofFn_half, ofFn_full, ← List.append_assoc]; rfl
  chainOutput r c j x m := by
    show hash.chain_output r c j x m ⦃ _ ⦄
    unfold hash.chain_output
    simp only [lift, bind_tc_ok]
    refine spec_bind (opening_spec one ..) fun _ ⟨a, e, h⟩ =>
      spec_bind (finish_with_spec h (by simp) m) fun _ h => (spec_ok _).2 (digest_full (one_map () _ ▸ h ()) ?_)
    spelled
    rw [e, usize_cast_u64, Slice.len_val, bytes_length]
  draws r a c j x := spec_bind (draws_spec one r a c j x) fun _ ⟨_, hn, h⟩ => (spec_ok _).2 fun e b =>
    ⟨spec_mono (h false e b) fun _ h => digest_full (one_map () _ ▸ h ()) (by spelled; exact draw_bytes hn _),
      spec_mono (h true e b) fun _ h => digest_full (one_map () _ ▸ h ()) (by spelled; exact draw_bytes hn _)⟩
  wideDraws r a c j x := spec_bind (draws_spec wide r a c j x) fun _ ⟨_, hn, h⟩ => (spec_ok _).2 fun e b =>
    spec_mono (h false e b) fun _ h i hi => digest_full (wide_map ⟨i, hi⟩ _ ▸ h ⟨i, hi⟩) (by spelled; exact draw_bytes hn _)
end VrfRefine.TableVrfHash
