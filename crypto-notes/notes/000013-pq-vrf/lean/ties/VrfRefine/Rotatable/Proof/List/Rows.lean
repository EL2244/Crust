import VrfRefine.Rotatable.Proof.List.Planes
import VrfRefine.Rotatable.Proof.List.Multilinear
/-! # The public list -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset Function
open Rust
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At

theorem row_consts : list.rows.CHUNK_VARIABLES.val = 6 ∧ list.rows.CHUNK_BLOCKS.val = 64 ∧ list.rows.MIN_LOG_ROWS.val = 15 := by
  simp [global_simps]
/-- The row at place p of the sumcheck's order. -/
def rowOf (p : ℕ) : ℕ := 512 * (64 * (p / 2 ^ 15) + p % 64) + rr (p / 64 % 512)
theorem ml_rows (e : ℕ) (p f : ℕ → K) : ml (15 + e) p (fun i => f (rowOf i)) = ∑ b ∈ range (2 ^ (6 + e)),
    wn (eqs p) 6 (b % 64) * wn (eqs (from' p 15)) e (b / 64) * ml 9 (from' p 6) fun i => f (512 * b + rr i) := by
  rw [ml, ws_split, pow_add, sum_range_mul, ws]
  refine sum_congr rfl fun c _ => ?_
  rw [show 15 = 6 + 9 from rfl, ws_split]
  simp only [ws, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => sum_congr rfl fun i hi => ?_
  have hb : b < 64 := mem_range.1 hb
  have hi : i < 512 := mem_range.1 hi
  rw [show rowOf (b + 2 ^ 6 * i + 2 ^ (6 + 9) * c) = 512 * (b + 2 ^ 6 * c) + rr i by
      unfold rowOf; congr 2 <;> omega, show (b + 2 ^ 6 * c) % 64 = b by omega, show (b + 2 ^ 6 * c) / 64 = c by omega]
  exact (by intros; ring : ∀ a b c d : K, a * (b * (c * d)) = c * a * (b * d)) _ _ _ _
theorem rr_lt {p : ℕ} (h : p < 512) : rr p < 512 := by unfold rr; omega
variable {r : list.rows.Rows} {e width : ℕ} {t : ℕ → ℕ → F2}
theorem Sliced.pow (h : Sliced r e width t) : 2 ^ (6 + e) ≤ 2048 := (Nat.pow_le_pow_right (by omega) (by have := h.small; omega) : _ ≤ 2 ^ 11)
theorem blocks_spec (h : Sliced r e width t) : list.rows.Rows.blocks r ⦃ n => n.val = 2 ^ (6 + e) ⦄ := by
  have := consts; have := h.log; have := h.small
  unfold list.rows.Rows.blocks
  step as ⟨i, hi⟩; step as ⟨n, hn⟩
  rw [hn]; congr 1; omega
theorem block_spec (h : Sliced r e width t) (b : Usize) (hb : b.val < 2 ^ (6 + e)) : list.rows.Rows.block r b
    ⦃ s => s.val.length = width ∧ ∀ j < width, ∀ i < 512, bk s.val[j]! i = algebraMap F2 K (t (512 * b.val + i) j) ⦄ := by
  have := h.pow; have := h.narrow; have := h.length; have hw := h.width_eq; have := usize_big
  have : (b.val + 1) * width ≤ 2 ^ (6 + e) * width := Nat.mul_le_mul_right _ hb
  have : 2 ^ (6 + e) * width ≤ 2048 * 1024 := Nat.mul_le_mul ‹_› ‹_›
  have : (b.val + 1) * width = b.val * width + width := Nat.succ_mul ..
  unfold list.rows.Rows.block
  step as ⟨i, hi⟩; step as ⟨j, hj⟩; step as ⟨k, hk⟩
  rw [hw] at hi; rw [hw, hj] at hk
  step as ⟨s, hs, hl⟩
  refine ⟨by scalar_tac, fun j hj n hn => ?_⟩
  rw [hs, slice_at' _ (by omega), ← bk_eq, hi, h.bits _ _ _ hb hj hn]
theorem rows_evaluate_spec (h : Sliced r e width t) (w p : Slice arch.poly.Gf128) (hw : w.val.length = width) (hp : p.val.length = 15 + e) :
    list.rows.Rows.evaluate r w p ⦃ x => fe x = ∑ j ∈ range width,
      fv w.val j * ml (15 + e) (fv p.val) fun i => algebraMap F2 K (t (rowOf i) j) ⦄ := by
  have := row_consts; have := h.small; have := h.narrow
  unfold list.rows.Rows.evaluate
  simp only [global_simps]
  step as ⟨s, hs, ls⟩; step as ⟨a, la, ha⟩; step as ⟨s1, hs1, ls1⟩; step as ⟨b, lb, hb⟩; step as ⟨s2, hs2, ls2⟩; step as ⟨c, lc, hc⟩
  step as ⟨C, hC⟩; step as ⟨T⟩; step as ⟨z, hz⟩; step with blocks_spec h as ⟨n, hn⟩
  have l0 : s.val.length = 6 := by scalar_tac
  have l1 : s1.val.length = 9 := by scalar_tac
  have l2 : s2.val.length = e := by scalar_tac
  rw [l0] at la ha; rw [l1] at lb hb; rw [l2] at lc hc
  let f (k : ℕ) : K := ∑ j ∈ range width, fv w.val j * algebraMap F2 K (t k j)
  refine index_loop _ (fun k (s : list.bitslice.Tables × U128) => fe s.2 = ∑ b ∈ range k, wn (eqs (fv p.val)) 6 (b % 64) *
    wn (eqs (from' (fv p.val) 15)) e (b / 64) * ml 9 (from' (fv p.val) 6) fun i => f (512 * b + rr i)) _ _ _ _ (by simp) (by simpa) ?_ ?_
  · rintro k it it' ⟨T, x⟩ hk e' hx
    have hk : k.val < 64 * 2 ^ e := by rw [hn, pow_add] at hk; exact hk
    loop_body list.rows.Rows.evaluate_loop.body e'
    step with block_spec h as ⟨B, lB, hB⟩; step as ⟨v, T', hv⟩; step as ⟨i, hi⟩; step as ⟨g, hg⟩; step as ⟨i1, hi1⟩; step as ⟨g1, hg1⟩
    step as ⟨q, hq⟩; step as ⟨d, hd⟩
    · simp [lb]
    step as ⟨g3, h3⟩; step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    have e0 : fe g = wn (eqs (fv p.val)) 6 (k.val % 64) := by
      rw [hg, hi]; refine (ha _ (by omega)).trans (wn_congr (fun j hj => ?_) _)
      rw [eqs, hs, fv_slice _ (by omega), zero_add]; rfl
    have e1 : fe g1 = wn (eqs (from' (fv p.val) 15)) e (k.val / 64) := by
      rw [hg1, hi1, ← fv_drop, ← hs2]; exact hc _ (by omega)
    have e2 : fe d = ml 9 (from' (fv p.val) 6) fun i => f (512 * k.val + rr i) := by
      rw [hd, show (Array.to_slice v).val.length = 2 ^ 9 by simp]
      rw [ml, ws]
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.1 hi
      rw [mul_comm]; refine congrArg₂ _ ?_ ?_
      · rw [deref_val]; refine (hb i hi).trans (wn_congr (fun j hj => ?_) _)
        rw [eqs, hs1, fv_slice _ (by omega)]; rfl
      · rw [to_slice_val]; refine (hv i hi).trans ?_
        rw [comb, hw]; exact sum_congr rfl fun j hj => by rw [hB j (mem_range.1 hj) _ (rr_lt hi)]
    rw [sum_range_succ, ← hx, hy, h3, hq, e0, e1, e2, mul_comm]
  · rintro it it' ⟨T, x⟩ e' hx
    loop_body list.rows.Rows.evaluate_loop.body e'
    refine ⟨_, rfl, ?_⟩
    rw [hx, hn, ← ml_rows e _ f, ml, ws_sum]; simp only [ws_mul]
theorem gather_spec {W : Usize} (x : Slice (Array U64 W)) (a w : Usize) (ha : a.val + 512 ≤ x.val.length) (hw : w.val < W.val) :
    list.rows.gather x a w ⦃ s => ∀ i < 64, ∀ q < 8, ∀ c, tb s.val[i]! q c = x.val[a.val + (64 * q + i)]!.val[w.val]!.val.testBit c ⦄ := by
  have := consts
  unfold list.rows.gather
  step as ⟨b, hb⟩; step as ⟨y, hy, ly⟩; step as ⟨z⟩
  refine spec_mono (fill_loop _ (fun i (s : Blk) => ∀ q < 8, s.val[q]! = y.val[64 * q + i]!.val[w.val]!) _ _ _ (by simp) (by simp) ?_ ?_)
    fun s hs i hi q hq c => by rw [tb, hs.1 i (by simp) (by simpa using hi) q hq, hy, slice_at' _ (by omega)]
  · intro i it it' s _ hi e _ _
    loop_body list.rows.gather_loop0.body e
    have : list.rows.gather_loop0_loop0 ⟨0#usize, 8#usize⟩ w y i (Array.repeat 8#usize 0#u64)
        ⦃ s => ∀ q < 8, s.val[q]! = y.val[64 * q + i.val]!.val[w.val]! ⦄ := by
      refine spec_mono (fill_loop _ (fun q (v : U64) => v = y.val[64 * q + i.val]!.val[w.val]!) _ _ _ (by simp) (by simp) ?_ ?_)
        fun s hs q hq => hs.1 q (by simp) (by simpa using hq)
      · intro q it it' s _ hq e _ _
        loop_body list.rows.gather_loop0_loop0.body e
        have : y.val.length = 512 := by scalar_tac
        step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨u, hu⟩; step as ⟨v, hv⟩; step with Array.update_spec as ⟨s', hs'⟩
        rw [hs', hv, hu, h2, h1]
      · intro it it' s e
        loop_body list.rows.gather_loop0_loop0.body e
        exact (spec_ok _).2 rfl
    step with this as ⟨v, hv⟩
    simp only [arch.block.Block.new, bind_tc_ok]
    step with Array.update_spec as ⟨s', hs'⟩
    exact ⟨v, hv, by rw [hs']⟩
  · intro it it' s e
    loop_body list.rows.gather_loop0.body e
    exact (spec_ok _).2 rfl
theorem rows_new_spec (n : Usize) (x : Slice (Array U64 10#usize)) (hn : n.val = 15 + e) (he : e ≤ 5) (hx : x.val.length = 2 ^ (15 + e)) :
    list.rows.Rows.new n x ⦃ r => Sliced r e 640 fun i j => Vrf.Math.bit (num x.val[i]!.val) j ⦄ := by
  have := consts; have := usize_big
  have hp : 2 ^ (6 + e) ≤ 2 ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
  have hq : 2 ^ (15 + e) = 512 * 2 ^ (6 + e) := by ring
  unfold list.rows.Rows.new
  step as ⟨w, hw⟩; step as ⟨i, hi⟩; step as ⟨m, hm⟩
  rw [show i.val = 6 + e by omega] at hm
  step as ⟨_⟩
  let P (k : ℕ) (c : alloc.vec.Vec Blk) := c.val.length = 64 * k ∧ ∀ b j i, j < 640 → b * 640 + j < 64 * k → i < 512 →
    blockBit c.val[b * 640 + j]! i = Vrf.Math.bit (num x.val[512 * b + i]!.val) j
  have (c : alloc.vec.Vec Blk) (hc : c.val = []) : list.rows.Rows.new_loop0 ⟨0#usize, m⟩ x c ⦃ c => P (10 * m.val) c ⦄ := by
    refine index_loop _ (fun k c => P (10 * k) c) _ _ _ _ (by simp) ⟨by simp [hc], by simp⟩ ?_ ?_
    · intro b it it' c hb e h
      loop_body list.rows.Rows.new_loop0.body e
      have : list.rows.Rows.new_loop0_loop0 ⟨0#usize, 10#usize⟩ x c b ⦃ c => P (10 * (b.val + 1)) c ⦄ := by
        refine index_loop _ (fun k c => P (10 * b.val + k) c) _ _ _ _ (by simp) h ?_ ?_
        · rintro u it it' c hu e ⟨hl, h⟩
          have hu : u.val < 10 := by simpa using hu
          loop_body list.rows.Rows.new_loop0_loop0.body e
          step as ⟨a, ha⟩; step with gather_spec as ⟨s, hs⟩; step as ⟨s', hs'⟩
          refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp; omega)) fun c' hc' => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
          · simp [hc', hl]; omega
          intro b' j i hj hlt hi
          rw [hc', append_at]
          split_ifs with k
          · exact h b' j i hj (by omega) hi
          obtain rfl : b' = b.val := by omega
          rw [blockBit, bit_num, bit_num, Vrf.Math.bit, Vrf.Math.bit, show j / 64 = u.val by omega, to_slice_val,
            show b.val * 640 + j - c.val.length = j % 64 by omega]
          have := (hs' (i / 64) (by omega) (j % 64) (by omega) (i % 64) (by omega)).trans (hs _ (by omega) _ (by omega) _)
          rw [show a.val + (64 * (i / 64) + i % 64) = 512 * b.val + i by omega] at this
          rw [← this]; rfl
        · intro it it' c e h
          loop_body list.rows.Rows.new_loop0_loop0.body e
          exact ⟨_, rfl, h⟩
      exact spec_bind this fun c' hc' => (spec_ok _).2 ⟨_, rfl, hc'⟩
    · intro it it' c e h
      loop_body list.rows.Rows.new_loop0.body e
      exact ⟨_, rfl, h⟩
  refine spec_bind (this _ rfl) fun c ⟨hl, hc⟩ => (spec_ok _).2 ?_
  exact ⟨hn, he, hw, by omega, by simp only; omega, fun b j i hb hj hi => hc b j i hj (by omega) hi⟩
end VrfRefine.Rotatable
