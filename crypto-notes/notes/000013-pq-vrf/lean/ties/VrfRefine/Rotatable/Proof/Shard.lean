import VrfRefine.Rotatable.Proof.List.ShardNew
/-! # The shard implements the model's relation -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset Function
open Rust hiding le
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At

variable {cap : ℕ} {g : Table cap} {long : Bool} {A : Type} {I : vole.ring.Ring A} {v : A → K} {deg : A → ℕ}
theorem Appends.get {n : ℕ} {l l' : List A} {f : ℕ → K} (h : Appends v deg n l l' f) : l'.length = l.length + n ∧
    (∀ i < l.length, nth v l' i = nth v l i) ∧ (∀ i < n, nth v l' (l.length + i) = f i) ∧ ((∀ a ∈ l, deg a ≤ 9) → ∀ a ∈ l', deg a ≤ 9) := by
  obtain ⟨m, rfl, h1, h2⟩ := h
  have : m.length = n := by simpa using congrArg List.length h1
  refine ⟨by simp [this], fun i hi => by simp [nth, List.getElem?_append_left, hi], fun i hi => ?_,
    fun h a ha => (List.mem_append.1 ha).elim (h a) (h2 a)⟩
  simp [nth, h1, hi]
theorem nth_lifted (l : List A) (k : ℕ) (hk : 128 ≤ k) (hl : k + 64 ≤ l.length) {i : ℕ} (hi : i < k) :
    ((l.slice 0 (k + 64)).take 128 ++ (l.slice 0 (k + 64)).drop 192)[i]? = l[if i < 128 then i else i + 64]? := by
  rw [List.getElem?_append, List.slice, List.drop_zero, List.length_take, List.length_take, show min 128 (min (k + 64 - 0) l.length) = 128 by omega]
  split_ifs with c
  · simp [c, show i < k + 64 by omega]
  · simp [show 192 + (i - 128) = i + 64 by omega, hi]
variable [X : Ext] (hX : Computes X g) (hc : 2 ^ 25 ≤ cap) (h : Builds long)
include hX hc in
theorem shard_implements (hI : Graded I v deg) {e : ℕ} {x : rotation.Shard} {s : Shard e} {t} (hx : IsShard g long x s t) :
    Implements g (rotation.Shard.Insts.Rotatable_vrfVoleRelation I) v deg x (shard h e) 1433 s where
  shape := by
    simp only [rotation.Shard.Insts.Rotatable_vrfVoleRelation.shape, rotation.Rotation.key_size, keys.PublicKey.key_size,
      list.rows.Rows.impl.log_len, bind_tc_ok, hx.rot.odd.size]
    have := hx.rows.log; have := hx.rows.small
    exact spec_mono (shape_spec _ (by omega)) fun r hr => ⟨hr.1, by rw [hr.2, pads_sz, hx.rows.log]⟩
  first f hf := by
    refine spec_mono (hX.shard _ _ _ _ f hf) fun d hd => hd.trans ?_
    have : bytes x.rows_digest.val = le 32 (dig x.rows_digest) := by
      have := le_number (bytes x.rows_digest.val)
      rw [bytes_length, show x.rows_digest.val.length = 32 by simp] at this; exact this.symm
    simp only [shard, val_bind, val_H, val_pure, pair_eq hx.rot.odd, pair_eq hx.rot.even, ← hx.rot.digest, ← hx.digest, this]
    rfl
  constraints w rc lw dw r0 ls lp dp := by
    have := keyBits_le long
    have lw : w.val.length = 2 * stringBits long := lw
    have sb : stringBits long = keyBits long + 64 + 320 := rfl
    simp only [rotation.Shard.Insts.Rotatable_vrfVoleRelation.constraints, rotation.Rotation.key_size, keys.PublicKey.key_size,
      bind_tc_ok, hx.rot.odd.size]
    step with VrfRefine.Rotatable.witness_bits_spec as ⟨n, hn⟩; step as ⟨a, ha, la⟩; step as ⟨b, hb, lb⟩
    have la : a.val.length = stringBits long := by scalar_tac
    have lb : b.val.length = stringBits long := by scalar_tac
    have da : ∀ y ∈ a.val, deg y ≤ 1 := fun y hy => dw y (List.mem_of_mem_drop (List.mem_of_mem_take (ha ▸ hy)))
    have db : ∀ y ∈ b.val, deg y ≤ 1 := fun y hy => dw y (List.mem_of_mem_drop (hb ▸ hy))
    refine spec_bind (check_opening_spec hX hc hI hx.rot.odd a la da _ (by simp)) fun c1 h1 => ?_
    obtain ⟨l1, -, g1, d1⟩ := h1.get
    refine spec_bind (check_opening_spec hX hc hI hx.rot.even b lb db _ (by simp [l1])) fun c2 h2 => ?_
    obtain ⟨l2, o2, g2, d2⟩ := h2.get
    step with VrfRefine.Rotatable.lifted_bits_spec as ⟨i, hi'⟩; step as ⟨a', ha', la'⟩
    refine spec_bind (push_key_bits_spec (long := long) hI a' (by scalar_tac) _ (by simp)) fun k1 hk1 => ?_
    step with VrfRefine.Rotatable.lifted_bits_spec as ⟨i', hi''⟩; step as ⟨b', hb', lb'⟩
    have la' : a'.val.length = keyBits long + 64 := by scalar_tac
    have lb' : b'.val.length = keyBits long + 64 := by scalar_tac
    have lk1 : k1.val.length = keyBits long := by simp [hk1, la']; omega
    refine spec_bind (push_key_bits_spec hI b' lb' _ (by omega)) fun k2 hk2 => ?_
    simp only [show (alloc.vec.Vec.new A).val = [] from rfl, List.length_nil, zero_add, List.nil_append] at l1 g1 d1 hk1
    let pt := point (shard (cap := cap) h e) (nth v w.val) (nth v rc.pads.val)
    have part (c : Bool) (y : Lifted long) : Task.keyPart (keys long) (pt ∘ .inl) c y = nth v (cond c b a).val y := by
      show nth v w.val (pairNo (.inl (c, y))).val = _
      have := y.2
      cases c <;> simp [pairNo_val, nth, ha, hb, hn, List.slice, Nat.add_comm, show y.val < stringBits long from this]
    refine spec_bind (constraints_spec (shards h e) s hX hI ⟨ls, lp, dp⟩ (j := 0) ⟨rfl, rfl, r0, rfl⟩ hx.rot.circuit (good hx.rot.circuit) rfl rfl
      hx.rows rfl (fun i hi k hk => ?_) _ (by simp [hk2, lk1, lb']; omega) (fun y hy => ?_) (fun j => (shards h e).key j (pt ∘ .inl))
      (fun i hi => ?_) c2 (by have := usize_big; rw [l2, l1]; show _ + 24 < _; omega)) fun ⟨rc', c3⟩ ⟨hr, h3⟩ => ?_
    · rw [← order_val e hi]; exact (hx.table _ k hk).symm
    · simp only [deref_val, hk2, hk1, ha', hb', List.mem_append] at hy
      rcases hy with ((hy | hy) | hy) | hy
      exacts [da y (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take hy))),
        da y (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_drop hy))),
        db y (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take hy))),
        db y (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_drop hy)))]
    · obtain ⟨e1, e2⟩ := keyName_val hi
      have := Nat.mod_lt i (show 0 < keyBits long by omega)
      show Bytes.read _ (if (keyName long i).2.val < 128 then (keyName long i).2.val else (keyName long i).2.val + 64) = _
      rw [e1, e2]
      refine (dif_pos (show _ < keyBits long + 64 + 320 by split_ifs <;> omega)).trans ?_
      rw [part, deref_val, hk2, List.append_assoc, nth, nth,
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_append, lk1]
      congr 2
      dsimp only
      by_cases c : i < keyBits long
      · rw [if_pos c, hk1, ha', hi', Nat.mod_eq_of_lt c, decide_eq_false (by omega)]
        exact (nth_lifted a.val _ (by omega) (by omega) c).symm
      · rw [if_neg c, hb', hi'', decide_eq_true (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        exact (nth_lifted b.val _ (by omega) (by omega) (by omega)).symm
    · obtain ⟨l3, o3, g3, d3⟩ := h3.get
      refine (spec_ok _).2 ⟨hr.digest.trans (dg_end g).symm, by show c3.val.length = _; rw [l3, l2, l1]; rfl, d3 (d2 (d1 (by simp))), ?_⟩
      rintro ((k | ⟨c, i⟩ | ⟨y, _⟩) | d | _ | _) hk
      · exact absurd hk (by show ¬ 1433 + _ < _; omega)
      · have := i.2
        show nth v c3.val (704 * c.toNat + i.val) = (keys long).keyCheck (cond c s.even s.odd) i (Task.keyPart (keys long) (pt ∘ .inl) c)
        rw [funext (part c)]
        cases c
        · simp only [Bool.toNat_false, Nat.mul_zero, zero_add]
          rw [o3 _ (by omega), o2 _ (by omega), g1 _ this, dif_pos this]; rfl
        · rw [o3 _ (by simp; omega), Bool.toNat_true, Nat.mul_one]
          exact ((congrArg (fun n => nth v c2.val (n + i.val)) l1).symm.trans (g2 _ this)).trans (dif_pos this)
      · exact y.elim
      · have : d.val < 24 := d.2
        have := g3 (23 - d.val) (by show _ < 24 + 1; omega)
        rw [if_pos (by show _ < 24; omega), show (sz h e).top - 1 - (23 - d.val) = d.val by show 24 - 1 - _ = _; omega, l2, l1] at this
        exact this
      · have := g3 24 (by show _ < 24 + 1; omega)
        rw [if_neg (by show ¬ _ < 24; omega), l2, l1] at this
        exact this
      · exact absurd hk (by show ¬ 1433 + _ < _; omega)
end VrfRefine.Rotatable
