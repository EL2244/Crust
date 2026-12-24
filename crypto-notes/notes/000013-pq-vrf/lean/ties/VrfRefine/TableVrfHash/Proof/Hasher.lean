import VrfRefine.TableVrfHash.Proof.Pad
/-! # The hasher, for any word whose lanes compress as SHA-256 does -/
namespace VrfRefine.TableVrfHash
open Aeneas Aeneas.Std Result Aeneas.Std.WP Rust table_vrf_hash Vrf.Hash
open Common (Bytes)
open TableVrf (spell spell_append spell_length from_be take_four)

/-- A word type read as lanes of 32 bits. -/
structure Reading {W : Type} (inst : sha256.Word W) (ι : Type) where
  get : ι → W → U32
  all : U32 → W
  splat : ∀ x, inst.splat x = ok (all x)
  get_all : ∀ i x, get i (all x) = x
  compress : ∀ h b, inst.compress h b ⦃ y =>
    ∀ i, bits (y.val.map (get i)) = Sha256.compress (bits (h.val.map (get i))) (bits (b.val.map (get i))) ⦄
variable {W ι : Type} {inst : sha256.Word W} (R : Reading inst ι)
/-- The hasher has taken the words l. -/
def Holds (s : sha256.Sha256 W) (l : List W) : Prop :=
  s.words_absorbed.val = l.length ∧ s.block.val.take (l.length % 16) = l.drop (16 * (l.length / 16)) ∧
    ∀ i, bits (s.state.val.map (R.get i)) = chain (l.map (R.get i))
@[simp] theorem Reading.map_all (i : ι) (l : List U32) : (l.map R.all).map (R.get i) = l := by
  simp [Function.comp_def, R.get_all]
variable {R}
theorem push_spec {s : sha256.Sha256 W} {l : List W} (h : Holds R s l) (x : W) (hl : l.length + 1 < 2 ^ 64) :
    sha256.Sha256.push inst s x ⦃ t => Holds R t (l ++ [x]) ⦄ := by
  obtain ⟨h1, h2, h3⟩ := h
  have lb : s.block.val.length = 16 := s.block.property
  unfold sha256.Sha256.push
  step as ⟨i, hi⟩
  step as ⟨f, hf⟩
  have vf : f.val = l.length % 16 := by
    rw [hf, UScalar.cast_val_eq, hi, h1]
    exact Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with e | e <;> simp [e] <;> omega)
  step as ⟨y, back, hy, hb⟩
  step as ⟨n, hn⟩
  have k : (back x).val.take (l.length % 16 + 1) = l.drop (16 * (l.length / 16)) ++ [x] := by
    rw [hb, Array.set_val_eq, vf, List.take_add_one, List.take_set_of_le le_rfl, h2, List.getElem?_set_self (by omega)]; rfl
  have ln : (l ++ [x]).length = l.length + 1 := by simp
  split
  · rename_i c
    have c : l.length % 16 = 15 := by rw [← vf, c]; rfl
    refine spec_bind (R.compress _ _) fun a ha => (spec_ok _).2 ⟨by rw [ln, ← h1]; exact hn, ?_, fun i => ?_⟩
    · rw [ln, show (l.length + 1) % 16 = 0 by omega, List.take_zero, List.drop_of_length_le (by omega)]
    · rw [c, List.take_of_length_le (by simp)] at k
      rw [List.map_append, List.map_singleton, chain_push, List.length_map, if_pos c, ha, h3, k, List.map_append, List.map_drop]; rfl
  · rename_i c
    have c : l.length % 16 ≠ 15 := fun e => c (UScalar.eq_of_val_eq (vf.trans e))
    refine (spec_ok _).2 ⟨by rw [ln, ← h1]; exact hn, ?_, fun i => ?_⟩
    · rw [ln, show (l.length + 1) % 16 = l.length % 16 + 1 by omega, k, show (l.length + 1) / 16 = l.length / 16 by omega,
        List.drop_append_of_le_length (by omega)]
    · rw [List.map_append, List.map_singleton, chain_push, List.length_map, if_neg c, h3]
theorem initial : bits sha256.INITIAL_STATE.val = Sha256.H0 := by
  unfold sha256.INITIAL_STATE; rw [Array.make_val]; rfl
theorem new_spec (R : Reading inst ι) : sha256.Sha256.new inst ⦃ s => Holds R s [] ⦄ := by
  have : Inhabited W := ⟨R.all 0#u32⟩
  unfold sha256.Sha256.new
  rw [R.splat, bind_tc_ok]
  refine spec_bind (fill_loop _ (fun j x => x = R.all sha256.INITIAL_STATE.val[j]!) _ _ _ (by simp) (by simp) ?_ ?_) fun y h =>
    (spec_ok _).2 ⟨rfl, by simp, fun i => ?_⟩
  · intro i it it' x _ hi e _ _
    have : i.val < 8 := by simpa using hi
    simp only [sha256.Sha256.new_loop.body, e, bind_tc_ok, R.splat]
    step*
    rw [a_post, i1_post, getElem!_pos _ i.val (by simpa)]
  · intro it it' x e; simp [sha256.Sha256.new_loop.body, e]
  · rw [show chain _ = Sha256.H0 by simp [chain], ← initial]; congr 1
    refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    have hj : j < 8 := by simpa using h1
    have := h.1 j (by simp) hj
    rw [getElem!_pos _ j (by simpa), getElem!_pos _ j h2] at this
    rw [List.getElem_map, this, R.get_all]
theorem absorb_spec {s : sha256.Sha256 W} {l : List W} (h : Holds R s l) (x : Slice W) (hl : l.length + x.val.length < 2 ^ 64) :
    sha256.Sha256.absorb inst s x ⦃ t => Holds R t (l ++ x.val) ⦄ := by
  refine index_loop _ (fun k t => Holds R t (l ++ x.val.take k)) _ _ _ s (by simp) (by simpa) ?_ ?_
  · intro i it it' t hi e ht
    have : i.val < x.val.length := by simpa using hi
    simp only [sha256.Sha256.absorb_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    refine spec_bind (push_spec ht y (by simp; omega)) fun u hu => (spec_ok _).2 ⟨u, rfl, ?_⟩
    rwa [List.take_succ_eq_append_getElem this, ← hy, ← List.append_assoc]
  · intro it it' t e ht
    simp only [sha256.Sha256.absorb_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨t, rfl, by simpa using ht⟩
theorem shared_spec {s : sha256.Sha256 W} {l : List W} (h : Holds R s l) (x : Slice U32) (hl : l.length + x.val.length < 2 ^ 64) :
    sha256.Sha256.absorb_shared inst s x ⦃ t => Holds R t (l ++ x.val.map R.all) ⦄ := by
  refine index_loop _ (fun k t => Holds R t (l ++ (x.val.take k).map R.all)) _ _ _ s (by simp) (by simpa) ?_ ?_
  · intro i it it' t hi e ht
    have : i.val < x.val.length := by simpa using hi
    simp only [sha256.Sha256.absorb_shared_loop.body, e, bind_tc_ok, R.splat]
    step as ⟨y, hy⟩
    refine spec_bind (push_spec ht _ (by simp; omega)) fun u hu => (spec_ok _).2 ⟨u, rfl, ?_⟩
    rwa [List.take_succ_eq_append_getElem this, ← hy, List.map_append, ← List.append_assoc]
  · intro it it' t e ht
    simp only [sha256.Sha256.absorb_shared_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨t, rfl, by simpa using ht⟩
theorem split_spec (v : U64) : sha256.split_u64 v ⦃ a =>
    ∃ hi lo : U32, a.val = [hi, lo] ∧ hi.val = v.val / 2 ^ 32 ∧ lo.val = v.val % 2 ^ 32 ⦄ := by
  have : v.val < 2 ^ 64 := v.bv.isLt
  unfold sha256.split_u64
  step*
  refine ⟨i1, i2, by simp, ?_, ?_⟩
  · rw [i1_post, UScalar.cast_val_eq, i_post, Nat.shiftRight_eq_div_pow]; exact Nat.mod_eq_of_lt (by simp; omega)
  · rw [i2_post, UScalar.cast_val_eq]; rfl
theorem close_spec {s : sha256.Sha256 W} {l : List W} (h : Holds R s l) (hl : l.length + 18 < 2 ^ 64) (n : U64) (m : ι → Bytes)
    (hm : ∀ i, spell (l.map (R.get i)) = m i ++ [0x80] ++ List.replicate (3 - (m i).length % 4) 0 ∧ n.val = 8 * (m i).length % 2 ^ 64) :
    sha256.Sha256.close inst s n ⦃ y => ∀ i, spell (y.val.map (R.get i)) = Sha256.sha256 (m i) ⦄ := by
  unfold sha256.Sha256.close
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨z, hz⟩
  have vz : z.val = (30 - l.length % 16) % 16 := by rw [hz, hj, hi, h.1]
  refine spec_bind (Pₘ := fun t => Holds R t (l ++ (List.replicate z.val 0#u32).map R.all)) (span_loop
    core.iter.range.IteratorRange.next_U64_spec _ (fun k t => Holds R t (l ++ (List.replicate k 0#u32).map R.all)) _ _ _ s
      (by simpa) ?_ ?_) fun t ht => ?_
  · intro k it it' t _ hk e ht
    simp only [sha256.Sha256.close_loop.body, e, bind_tc_ok, R.splat]
    refine spec_bind (push_spec ht _ (by simp; omega)) fun u hu => (spec_ok _).2 (.inl ⟨u, rfl, ?_⟩)
    rwa [List.replicate_succ', List.map_append, ← List.append_assoc]
  · intro it it' t e ht
    simp only [sha256.Sha256.close_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨t, rfl, by simpa using ht⟩
  refine spec_bind (split_spec n) fun a ⟨hi, lo, ea, e1, e2⟩ => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (shared_spec ht _ (by simp; omega)) fun u hu => (spec_ok _).2 fun i => ?_
  obtain ⟨p, q⟩ := hm i
  refine sha256_of_pad (pad_words (hi := hi) (lo := lo) p (by omega) (by omega)) ?_
  rw [hu.2.2 i, to_slice_val, ea, List.map_append, List.map_append, R.map_all, R.map_all, List.length_map, vz]
theorem finish_spec {s : sha256.Sha256 W} {l : List W} (h : Holds R s l) (hl : l.length + 19 < 2 ^ 64) :
    sha256.Sha256.finish inst s ⦃ y => ∀ i, spell (y.val.map (R.get i)) = Sha256.sha256 (spell (l.map (R.get i))) ⦄ := by
  unfold sha256.Sha256.finish
  simp only [lift, bind_tc_ok, R.splat]
  refine spec_bind (push_spec h _ (by omega)) fun t ht => close_spec ht (by simp; omega) _ _ fun i => ⟨?_, ?_⟩
  · rw [List.map_append, spell_append, List.map_singleton, R.get_all, spell_length, Nat.mul_mod_right, List.append_assoc]; rfl
  · rw [core.num.U64.wrapping_mul_val_eq, h.1, spell_length, List.length_map, Scalar.size_eq]
    show l.length * 32 % 2 ^ 64 = _
    congr 1; omega
theorem read_spec (m : Slice U8) (k : Usize) (h : k.val + 4 ≤ m.val.length) :
    node.read_word m k ⦃ x => spell [x] = bytes ((m.val.drop k.val).take 4) ⦄ := by
  have := m.property
  unfold node.read_word
  step*
  rw [spell_one, from_be, take_four _ _ h]; simp [*]
theorem finish_with_spec {s : sha256.Sha256 W} {l : List W} (h : Holds R s l) (hl : l.length < 2 ^ 63) (m : Slice U8) :
    sha256.Sha256.finish_with inst s m ⦃ y =>
      ∀ i, spell (y.val.map (R.get i)) = Sha256.sha256 (spell (l.map (R.get i)) ++ bytes m.val) ⦄ := by
  have := m.property; have := usize_small
  unfold sha256.Sha256.finish_with
  simp only [lift, bind_tc_ok, R.splat]
  step as ⟨w, hw⟩
  step as ⟨r, hr⟩
  simp only [Slice.len_val, Slice.length] at hw hr
  refine spec_bind (Pₘ := fun t => ∃ v : List U32, spell v = bytes (m.val.take (4 * w.val)) ∧ Holds R t (l ++ v.map R.all))
    (index_loop _ (fun k t => ∃ v : List U32, spell v = bytes (m.val.take (4 * k)) ∧ Holds R t (l ++ v.map R.all)) _ _ _ s
      (by simp) ⟨[], rfl, by simpa⟩ ?_ ?_) fun t ⟨v, hv, ht⟩ => ?_
  · rintro i it it' t hi e ⟨v, hv, ht⟩
    have := congrArg List.length hv
    simp only [spell_length, bytes_length, List.length_take] at this
    simp only [sha256.Sha256.finish_with_loop0.body, e, bind_tc_ok, R.splat]
    step as ⟨k, hk⟩
    refine spec_bind (read_spec m k (by omega)) fun x hx => ?_
    refine spec_bind (push_spec ht _ (by simp; omega)) fun u hu => (spec_ok _).2 ⟨u, rfl, v ++ [x], ?_, ?_⟩
    · rw [spell_append, hv, hx, hk, Nat.mul_succ, List.take_add, bytes_append]
    · rwa [List.map_append, ← List.append_assoc]
  · intro it it' t e ht
    simp only [sha256.Sha256.finish_with_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨t, rfl, ht⟩
  have lv := congrArg List.length hv
  simp only [spell_length, bytes_length, List.length_take] at lv
  refine spec_bind (fill_loop _ (fun j x => x = m.val[4 * w.val + j]!) _ _ _ (by simp) (by simp; omega) ?_ ?_) fun a ⟨a1, a2⟩ => ?_
  · intro i it it' x _ hi e _ _
    simp only [sha256.Sha256.finish_with_loop1.body, e, bind_tc_ok]
    step*
    rw [a_post, i3_post, getElem!_pos _ _ (by omega)]; simp only [i2_post, i1_post]
  · intro it it' x e; simp [sha256.Sha256.finish_with_loop1.body, e]
  step as ⟨b, hb⟩
  have eb : b.val = m.val.drop (4 * w.val) ++ [128#u8] ++ List.replicate (3 - m.val.length % 4) 0#u8 := by
    refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
    have hj : j < 4 := by simpa using h1
    have u1 := a1 j (by simp); have u2 := a2 j
    rw [getElem!_pos a.val j (by simpa)] at u1 u2
    simp only [hb, Array.set_val_eq, List.getElem_set, List.getElem_append, List.length_append, List.length_drop, List.length_singleton,
      List.getElem_drop, List.getElem_singleton, List.getElem_replicate]
    split_ifs <;> first | omega | rfl | (rw [u1 (by omega), getElem!_pos _ _ (by omega)]) | (rw [u2 (by omega), Array.repeat_val, getElem!_pos _ _ (by simpa), List.getElem_replicate])
  refine spec_bind (push_spec ht _ (by simp; omega)) fun t ht => close_spec ht (by simp; omega) _ _ fun i => ⟨?_, ?_⟩
  · rw [List.map_append, List.map_append, R.map_all, spell_append, spell_append, List.map_singleton, R.get_all, spell_one, from_be, hv, eb,
      List.length_append, spell_length, bytes_length, Nat.mul_add_mod]
    conv_rhs => enter [1, 1, 2]; rw [← List.take_append_drop (4 * w.val) m.val]
    simp only [List.append_assoc, bytes, List.map_append, List.map_replicate]; rfl
  · rw [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, core.num.U64.wrapping_mul_val_eq, h.1, usize_cast_u64,
      List.length_append, spell_length, List.length_map, bytes_length, Scalar.size_eq, Slice.len_val]
    show (l.length * 32 % 2 ^ 64 + m.val.length * 8 % 2 ^ 64) % 2 ^ 64 = _
    omega
end VrfRefine.TableVrfHash
