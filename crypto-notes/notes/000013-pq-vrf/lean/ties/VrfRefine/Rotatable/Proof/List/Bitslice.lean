import VrfRefine.Rotatable.Proof.List.Block
/-! # Weighted sums of blocks -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset Function
open Rust
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At

abbrev Blk := arch.block.Block
theorem consts : list.bitslice.TABLE_WIRES.val = 6 ∧ list.bitslice.TABLE_SIZE.val = 64 ∧ list.bitslice.TABLES.val = 4 ∧
    list.bitslice.BATCH_WIRES.val = 24 ∧ list.bitslice.BLOCK_ROWS.val = 512 ∧ list.bitslice.BLOCK_VARIABLES.val = 9 := by
  simp [global_simps]
theorem or_zero_spec (w : Slice Blk) (i : Usize) : list.bitslice.wire_or_zero w i ⦃ b => ∀ r, bk b r = bk w.val[i.val]! r ⦄ := by
  unfold list.bitslice.wire_or_zero
  dsimp only
  split_ifs with c
  · step as ⟨b, hb⟩; simp [hb]
  · step as ⟨b, _, hb⟩; rw [hb trivial, getElem!_neg w.val _ (by scalar_tac), bk_default]
/-- The sum of the wires from place a on that the n low bits of m name. -/
def subset (w : List Blk) (a n m r : ℕ) : K := ∑ u ∈ range n, bt m u * bk w[a + u]! r
theorem sums_spec (w : Slice Blk) (a : Usize) (h : a.val + 2 ≤ Usize.max) :
    list.bitslice.sums w a ⦃ s => ∀ m < 8, ∀ r, bk s.val[m]! r = subset w.val a.val 3 m r ⦄ := by
  unfold list.bitslice.sums
  step with or_zero_spec as ⟨x, hx⟩; step as ⟨i, hi⟩; step with or_zero_spec as ⟨y, hy⟩; step as ⟨j, hj⟩
  step with or_zero_spec as ⟨z, hz⟩
  step as ⟨_, h1⟩; step as ⟨_, _, h0⟩; step as ⟨_, h2⟩; step as ⟨_, h3⟩; step as ⟨_, h4⟩
  intro m hm r
  interval_cases m <;> simp [Array.make, subset, sum_range_succ, bt, Nat.testBit_eq_decide_div_mod_eq, *]
theorem subset_join (w : List Blk) (a : ℕ) {i j : ℕ} (hj : j < 8) (r : ℕ) :
    subset w a 6 (8 * i + j) r = subset w a 3 j r + subset w (a + 3) 3 i r := by
  rw [subset, show 6 = 3 + 3 from rfl, sum_range_add]
  congr 1 <;> refine sum_congr rfl fun u hu => ?_
  · rw [bt, show 8 * i = 2 ^ 3 * i from rfl, Nat.testBit_two_pow_mul_add _ hj, if_pos (mem_range.1 hu)]; rfl
  · rw [bt, show 8 * i = 2 ^ 3 * i from rfl, Nat.testBit_two_pow_mul_add _ hj, if_neg (by omega), Nat.add_sub_cancel_left, Nat.add_assoc]; rfl
def entry (T : list.bitslice.Tables) (t m : ℕ) : Blk := T.val[t]!.val[m]!
theorem fill_spec' (T : list.bitslice.Tables) (w : Slice Blk) (a : Usize) (h : a.val + 24 ≤ Usize.max) : list.bitslice.Tables.fill T w a
    ⦃ T' => ∀ t < 4, ∀ m < 64, ∀ r, bk (entry T' t m) r = subset w.val (a.val + 6 * t) 6 m r ⦄ := by
  have := consts
  refine index_loop _ (fun k T' => ∀ t < k, ∀ m < 64, ∀ r, bk (entry T' t m) r = subset w.val (a.val + 6 * t) 6 m r)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro t it it' T1 ht e h1
    loop_body list.bitslice.Tables.fill_loop0.body e
    step as ⟨i, hi⟩; step as ⟨i1, hi1⟩; step with sums_spec as ⟨lo, hlo⟩; step as ⟨i2, hi2⟩; step as ⟨i3, hi3⟩; step as ⟨i4, hi4⟩
    step with sums_spec as ⟨hi', hhi⟩
    rw [show i1.val = a.val + 6 * t.val by omega] at hlo; rw [show i4.val = a.val + 6 * t.val + 3 by omega] at hhi
    let P (k : ℕ) (T' : list.bitslice.Tables) := (∀ s ≠ t.val, ∀ m, entry T' s m = entry T1 s m) ∧
      ∀ m < k, ∀ r, bk (entry T' t.val m) r = subset w.val (a.val + 6 * t.val) 6 m r
    have : list.bitslice.Tables.fill_loop0_loop0 ⟨0#usize, 8#usize⟩ T1 t lo hi' ⦃ T' => P 64 T' ⦄ := by
      refine index_loop _ (fun k T' => P (8 * k) T') _ _ _ _ (by simp) ⟨fun _ _ _ => rfl, by simp⟩ ?_ ?_
      · intro i it it' T2 hi e h2
        loop_body list.bitslice.Tables.fill_loop0_loop0.body e
        have : list.bitslice.Tables.fill_loop0_loop0_loop0 ⟨0#usize, 8#usize⟩ T2 t lo hi' i ⦃ T' => P (8 * (i.val + 1)) T' ⦄ := by
          refine index_loop _ (fun k T' => P (8 * i.val + k) T') _ _ _ _ (by simp) h2 ?_ ?_
          · rintro j it it' T3 hj e ⟨h3, h4⟩
            loop_body list.bitslice.Tables.fill_loop0_loop0_loop0.body e
            step as ⟨b, hb⟩; step as ⟨b1, hb1⟩; step as ⟨b2, hb2⟩; step as ⟨j1, hj1⟩; step as ⟨j2, hj2⟩
            step as ⟨x, back, hx, hback⟩; step as ⟨x1, hx1⟩
            have l : t.val < T3.val.length := by simp; omega
            refine ⟨_, rfl, fun s hs m => ?_, fun m hm r => ?_⟩
            · rw [entry, hback, set_at l, if_neg hs]; exact h3 s hs m
            · rw [entry, hback, set_at l, if_pos rfl, hx1, set_at (by simp; scalar_tac)]
              split_ifs with c
              · rw [c, hj2, hj1, subset_join _ _ (by simpa using hj), hb2, hb, hb1, hlo _ (by simpa using hj), hhi _ (by simpa using hi)]
              · rw [hx]; exact h4 m (by omega) r
          · intro it it' T3 e h3
            loop_body list.bitslice.Tables.fill_loop0_loop0_loop0.body e
            exact ⟨_, rfl, h3⟩
        exact spec_bind this fun T3 h3 => (spec_ok _).2 ⟨_, rfl, h3⟩
      · intro it it' T2 e h2
        loop_body list.bitslice.Tables.fill_loop0_loop0.body e
        exact ⟨_, rfl, h2⟩
    step with this as ⟨T2, h2, h3⟩
    refine ⟨_, rfl, fun s hs m hm r => ?_⟩
    by_cases c : s = t.val
    · subst c; exact h3 m hm r
    · rw [h2 s c]; exact h1 s (by omega) m hm r
  · intro it it' T1 e h1
    loop_body list.bitslice.Tables.fill_loop0.body e
    exact ⟨_, rfl, fun t ht => h1 t (by omega)⟩
abbrev Picks := Array (Array U8 4#usize) 64#usize
def pick (S : Picks) (p t : ℕ) : ℕ := S.val[p]!.val[t]!.val
theorem add_to_spec (T : list.bitslice.Tables) (S : Picks) (x : Array Blk 64#usize) : list.bitslice.Tables.add_to T S x
    ⦃ y => ∀ p < 64, ∀ r, bk y.val[p]! r = bk x.val[p]! r + ∑ t ∈ range 4, bk (entry T t (pick S p t % 64)) r ⦄ := by
  have := consts
  refine index_loop _ (fun k (s : list.bitslice.Tables × Array Blk 64#usize) => s.1 = T ∧ ∀ p < 64, ∀ r,
    bk s.2.val[p]! r = bk x.val[p]! r + if p < k then ∑ t ∈ range 4, bk (entry T t (pick S p t % 64)) r else 0)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro p it it' ⟨T, y⟩ hp e ⟨rfl, h⟩
    loop_body list.bitslice.Tables.add_to_loop0.body e
    step as ⟨b, hb⟩
    have : list.bitslice.Tables.add_to_loop0_loop0 ⟨0#usize, 4#usize⟩ T S p b ⦃ T' b' => T' = T ∧
        ∀ r, bk b' r = bk b r + ∑ t ∈ range 4, bk (entry T t (pick S p.val t % 64)) r ⦄ := by
      refine index_loop _ (fun k (s : list.bitslice.Tables × Blk) => s.1 = T ∧
        ∀ r, bk s.2 r = bk b r + ∑ t ∈ range k, bk (entry T t (pick S p.val t % 64)) r) _ _ _ _ (by simp) (by simp) ?_ ?_
      · rintro t it it' ⟨T, c⟩ ht e ⟨rfl, h⟩
        loop_body list.bitslice.Tables.add_to_loop0_loop0.body e
        step as ⟨a, ha⟩; step as ⟨i, hi⟩; step as ⟨m, hm⟩; step as ⟨a1, ha1⟩; step as ⟨d, hd⟩; step as ⟨s, hs⟩
        refine ⟨_, rfl, rfl, fun r => ?_⟩
        have : m.val = pick S p.val t.val % 64 := by rw [hm, pick, ← ha, ← hi]; scalar_tac
        rw [hs, h, sum_range_succ, hd, ha1, this, add_assoc]; rfl
      · rintro it it' ⟨T, c⟩ e ⟨rfl, h⟩
        loop_body list.bitslice.Tables.add_to_loop0_loop0.body e
        exact ⟨_, rfl, rfl, h⟩
    step with this as ⟨T', b', hT, h'⟩; subst hT; step as ⟨y', hy⟩
    refine ⟨_, rfl, rfl, fun q hq r => ?_⟩
    have := h q hq r
    dsimp only at this ⊢
    rw [hy, set_at (by simpa using hp)]
    split_ifs with c c' c'
    · subst c; rw [h', hb, this, if_neg (by omega), add_zero]
    · omega
    · rw [this, if_pos (by omega)]
    · rw [this, if_neg (by omega)]
  · rintro it it' ⟨T, y⟩ e ⟨rfl, h⟩
    loop_body list.bitslice.Tables.add_to_loop0.body e
    exact ⟨_, rfl, fun p hp r => by rw [h p hp r, if_pos (by simpa using hp)]⟩
theorem enter_spec (S : Picks) (i : Usize) (hi : i.val < 24) (x : U64) : list.bitslice.enter S i x ⦃ S' => ∀ p < 64, ∀ t < 4, ∀ u < 6,
    (pick S' p t).testBit u = ((pick S p t).testBit u || (decide (6 * t + u = i.val) && x.val.testBit p)) ⦄ := by
  have := consts
  refine index_loop _ (fun k S' => ∀ p < 64, ∀ t < 4, ∀ u < 6, (pick S' p t).testBit u =
    ((pick S p t).testBit u || (decide (p < k) && decide (6 * t + u = i.val) && x.val.testBit p))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro p it it' S1 hp e h
    loop_body list.bitslice.enter_loop.body e
    step as ⟨i1, h1⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; step as ⟨i5, h5⟩; step as ⟨a, ha⟩; step as ⟨i6, h6⟩
    step as ⟨a1, back, ha1, hback⟩; step as ⟨a2, ha2⟩
    refine ⟨_, rfl, fun q hq t ht u hu => ?_⟩
    have b : i4.val.testBit u = (decide (u = i.val % 6) && x.val.testBit p.val) := by
      have : (UScalar.cast .U8 (i1 &&& 1#u64)).val = (x.val.testBit p.val).toNat := by
        rw [UScalar.cast_val_eq, UScalar.val_and, h1, show (1#u64 : U64).val = 1 from rfl, Nat.and_one_is_mod,
          Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
        exact Nat.mod_eq_of_lt (by simp; omega)
      rw [h4, this, show U8.size = 2 ^ 8 by simp [U8.size, U8.numBits], Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, h3]
      cases x.val.testBit p.val <;> simp
      have : i.val % 6 < 6 := Nat.mod_lt _ (by omega)
      exact (by decide : ∀ u < 6, ∀ a < 6, (decide (u < 8) && (decide (a ≤ u) && Nat.testBit 1 (u - a))) = decide (u = a)) u hu _ this
    have := h q hq t ht u hu
    simp only [pick, hback, set_at (show p.val < S1.val.length by simpa using hp)] at this ⊢
    split_ifs with c
    · subst c
      rw [ha2, set_at (by simp; omega), ha1]
      split_ifs with c
      · subst c; rw [UScalar.val_or, Nat.testBit_or, b, h6, ha, this]; grind
      · rw [this]; grind
    · rw [this]; grind
  · intro it it' S1 e h
    loop_body list.bitslice.enter_loop.body e
    exact ⟨_, rfl, fun p hp t ht u hu => by rw [h p hp t ht u hu]; simp [hp]⟩
theorem clone_array {T : Type} {N : Usize} (I : core.clone.Clone T) (h : ∀ x, I.clone x = ok x) (a : Array T N) :
    (core.clone.CloneArray N I).clone a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec I a fun x _ => h x)
  exact e
/-- c is prepared for the weights w. -/
def Ready (c : list.bitslice.Combination) (w : List U128) : Prop := c.subsets.val.length = (w.length + 23) / 24 ∧
  ∀ b < (w.length + 23) / 24, ∀ h < 2, ∀ p < 64, ∀ t < 4, ∀ u < 6,
    (pick c.subsets.val[b]!.val[h]! p t).testBit u = w[24 * b + 6 * t + u]!.val.testBit (64 * h + p)
@[step] theorem combination_spec (w : Slice arch.poly.Gf128) : list.bitslice.Combination.new w ⦃ c => Ready c w.val ⦄ := by
  have := consts
  unfold list.bitslice.Combination.new
  step as ⟨n, hn⟩
  step with alloc.vec.from_elem_spec as ⟨v, hv, _⟩
  · exact clone_array _ (clone_array _ (clone_array _ fun _ => rfl)) _
  have hn : n.val = (w.val.length + 23) / 24 := by simpa [this] using hn
  have : list.bitslice.Combination.new_loop ⟨0#usize, w.len⟩ w v ⦃ s => Ready ⟨s⟩ w.val ⦄ := by
    refine index_loop _ (fun k (s : alloc.vec.Vec (Array Picks 2#usize)) => s.val.length = n.val ∧ ∀ b < n.val, ∀ h < 2, ∀ p < 64,
      ∀ t < 4, ∀ u < 6, (pick s.val[b]!.val[h]! p t).testBit u =
        (decide (24 * b + 6 * t + u < k) && w.val[24 * b + 6 * t + u]!.val.testBit (64 * h + p))) _ _ _ _ (by simp)
      ⟨by simp [hv], fun b hb h hh p hp t ht u hu => by
        simp only [hv, pick, Array.repeat_val, replicate_at hb]
        rw [replicate_at (n := (2#usize).val) hh, Array.repeat_val, replicate_at (n := (64#usize).val) hp, Array.repeat_val,
          replicate_at (n := (4#usize).val) ht]; simp⟩ ?_ ?_
    · rintro i it it' s hi e ⟨hl, h⟩
      have hi : i.val < w.val.length := by simpa using hi
      loop_body list.bitslice.Combination.new_loop.body e
      step as ⟨g, hg⟩; step as ⟨g', eg⟩; subst eg; step as ⟨i1, h1⟩; step as ⟨pl, back, hpl, hback⟩; step as ⟨a, back1, ha, hback1⟩
      step as ⟨i2, h2⟩; step with enter_spec as ⟨a1, ha1⟩; step as ⟨a2, back2, ha2, hback2⟩; step as ⟨i4, h4⟩; step as ⟨i5, h5⟩
      step with enter_spec as ⟨a3, ha3⟩
      refine ⟨_, rfl, by simp [hback, hl], fun b hb k hk p hp t ht u hu => ?_⟩
      rw [hback, set_at (by omega)]
      have lo (y : U128) : (UScalar.cast .U64 y).val.testBit p = y.val.testBit p := by
        rw [UScalar.cast_val_eq, Nat.testBit_mod_two_pow]; simp [hp]
      split_ifs with c
      · subst c
        rw [hback2, set_at (by simp)]
        have h0 := h _ hb 0 (by omega) p hp t ht u hu
        have h1' := h _ hb 1 (by omega) p hp t ht u hu
        split_ifs with c
        · obtain rfl : k = 1 := c
          rw [ha3 p hp t ht u hu, ha2, hback1, set_at (by simp), if_neg (by simp), hpl, lo, h5, Nat.testBit_shiftRight, hg]
          erw [h1']
          by_cases c : 24 * i1.val + 6 * t + u = i.val
          · simp [c, show 6 * t + u = i4.val by omega]
          · simp [show 6 * t + u ≠ i4.val by omega, Nat.le_iff_lt_or_eq, c]
        · obtain rfl : k = 0 := by have : k ≠ 1 := c; omega
          rw [hback1, set_at (by simp), if_pos (by simp), ha1 p hp t ht u hu, ha, hpl, lo, hg]
          erw [h0]
          by_cases c : 24 * i1.val + 6 * t + u = i.val
          · simp [c, show 6 * t + u = i2.val by omega]
          · simp [show 6 * t + u ≠ i2.val by omega, Nat.le_iff_lt_or_eq, c]
      · rw [h b hb k hk p hp t ht u hu]
        simp [Nat.le_iff_lt_or_eq, show 24 * b + 6 * t + u ≠ i.val by omega]
    · rintro it it' s e ⟨hl, h⟩
      loop_body list.bitslice.Combination.new_loop.body e
      refine ⟨_, rfl, hl.trans hn, fun b hb k hk p hp t ht u hu => ?_⟩
      rw [h b (hn ▸ hb) k hk p hp t ht u hu]
      by_cases c : 24 * b + 6 * t + u < w.val.length
      · simp [c]
      · rw [getElem!_neg w.val _ c]; simp [c, show (default : U128).val = 0 from rfl]
  step with this as ⟨s, hs⟩
  exact hs
end VrfRefine.Rotatable
