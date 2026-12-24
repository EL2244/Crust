import VrfRefine.Rotatable.Proof.List.Products
/-! # The grid of a layer -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset Function
open Rust
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At

variable {S : list.prover.Summand} {t : list.trace.Trace} {x : Built} {e : ℕ} {V : ℕ → ℕ → K} {ws : List ℕ} {Λ : ℕ → K}
theorem Summed.wired (h : Summed S t x e ws Λ) : Wired S ws.length := ⟨h.gates, h.ops⟩
theorem Summed.pow (h : Summed S t x e ws Λ) : 2 ^ e ≤ 32 := (Nat.pow_le_pow_right (by omega) h.small : _ ≤ 2 ^ 5)
theorem corners_spec (h : Summed S t x e ws Λ) (ht : Filled t x e V) (k : Usize) (hk : k.val < 2 ^ e) (v) (hv : v.val = []) :
    list.prover.Summand.on_grid_loop0_loop0 ⟨0#usize, 64#usize⟩ S.operands t v k ⦃ r => r.val.length = 2 ^ 6 * ws.length ∧
      ∀ b < 64, ∀ o < ws.length, ∀ i < 512, bk r.val[b * ws.length + o]! i = V ws[o]! (512 * (64 * k.val + b) + i) ⦄ := by
  have := h.few; have := h.pow; have := usize_big
  refine index_loop _ (fun j (r : alloc.vec.Vec Blk) => r.val.length = j * ws.length ∧ ∀ b < j, ∀ o < ws.length, ∀ i < 512,
    bk r.val[b * ws.length + o]! i = V ws[o]! (512 * (64 * k.val + b) + i)) _ _ _ _ (by simp) (by simp [hv]) ?_ ?_
  · rintro j it it' r hj e' ⟨h1, h2⟩
    have hj : j.val < 64 := by simpa using hj
    loop_body list.prover.Summand.on_grid_loop0_loop0.body e'
    step as ⟨a, ha⟩; step as ⟨b, hb⟩
    refine spec_bind (trace_read_spec ht b (by rw [pow_add]; omega) _ ws h.kept (by simp [h.cols]) r
      (by have := Nat.mul_le_mul hj.le h.few; omega))
      fun r' ⟨m, m1, m2, m3⟩ => (spec_ok _).2 ⟨_, rfl, by simp [m1, h1, m2, Nat.succ_mul], fun c hc o ho i hi => ?_⟩
    rw [m1, append_at, h1]
    by_cases k : c = j.val
    · rw [k, if_neg (by omega), Nat.add_sub_cancel_left, m3 o ho i hi]; congr 3; omega
    · rw [if_pos (by nlinarith [show c + 1 ≤ j.val by omega]), h2 c (by omega) o ho i hi]
  · rintro it it' r e' h
    loop_body list.prover.Summand.on_grid_loop0_loop0.body e'
    exact ⟨_, rfl, h⟩
/-- The products of chunk c at the point y, on place i of its blocks. -/
def chunkSum (S : list.prover.Summand) (O : ℕ → ℕ → K) (y c i : ℕ) : K := ∑ g ∈ range S.gate_weights.val.length,
  fv S.gate_weights.val g * (gr 6 y (O (go S g 0)) (i + 2 ^ 9 * c) * gr 6 y (O (go S g 1)) (i + 2 ^ 9 * c))
theorem chunks_spec (h : Summed S t x e ws Λ) (ht : Filled t x e V) (q : alloc.vec.Vec U128) (lq : q.val.length = 2 ^ e) (s v sp T o)
    (ls : s.val.length = 729) (hs : ∀ y < 729, ∀ r, pv s.val[y]! r = 0) (lsp : sp.val.length = 64 * ws.length)
    (lo : o.val.length = S.gate_weights.val.length) :
    list.prover.Summand.on_grid_loop0 ⟨0#usize, q.len⟩ S.operands S.gate_operands S.gate_weights S.linear t q s v sp T o ⦃ r =>
      r.val.length = 729 ∧ ∀ y < 729, ∀ i < 512, pv r.val[y]! (rr i) = ∑ c ∈ range (2 ^ e), fv q.val c * chunkSum S (opT V ws) y c i ⦄ := by
  have := h.many
  refine index_loop _ (fun k (z : alloc.vec.Vec list.bitslice.Planes × alloc.vec.Vec Blk × alloc.vec.Vec Blk × list.bitslice.Tables ×
    alloc.vec.Vec Blk) => z.1.val.length = 729 ∧ z.2.2.1.val.length = 64 * ws.length ∧ z.2.2.2.2.val.length = S.gate_weights.val.length ∧
    ∀ y < 729, ∀ i < 512, pv z.1.val[y]! (rr i) = ∑ c ∈ range k, fv q.val c * chunkSum S (opT V ws) y c i) _ _ _ _ (by simp)
    ⟨ls, lsp, lo, fun y hy _ _ => hs y hy _⟩ ?_ ?_
  · rintro k it it' ⟨s, v, sp, T, o⟩ hk e' ⟨h1, h2, h3, h4⟩
    have hk : k.val < 2 ^ e := by simpa [lq] using hk
    dsimp only at h1 h2 h3 h4
    loop_body list.prover.Summand.on_grid_loop0.body e'
    simp only [alloc.vec.Vec.deref_mut]
    step as ⟨v1, hv1⟩; step with corners_spec h ht as ⟨v2, l2, hv2⟩
    refine spec_bind (push_each (·.val) _ (fun g (a : U128) => fe a = fv S.gate_weights.val g * fv q.val k) _ _ ?_
      (by loop_done list.prover.Summand.on_grid_loop0_loop1.body)) fun w ⟨l, w1, w2, w3⟩ => ?_
    · intro i it it' y hi e ly
      simp only [with_capacity_val, List.length_nil, vec_len_val] at ly hi
      loop_body list.prover.Summand.on_grid_loop0_loop1.body e
      step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨d, hd⟩; step as ⟨y', hy⟩
      exact ⟨_, _, rfl, hy, by rw [hd, ha, hb]; rfl⟩
    simp only [with_capacity_val, List.nil_append, vec_len_val] at w1 w2 w3
    step as ⟨C, hC⟩
    rw [deref_val, w1] at hC
    refine spec_bind (products_spec h.wired hC w2 (by omega) 6 T o.slice _ sp.slice s.slice (h3.trans w2.symm) (by simp [l2]) h2.ge h1)
      fun ⟨T', o', sp', s'⟩ ⟨p1, p2, p3, p4⟩ => (spec_ok _).2 ⟨_, rfl, p3.trans h1, p2.trans h2, p1.trans h3, fun y hy i hi => ?_⟩
    refine (p4 y hy _).trans ?_
    rw [sum_range_succ, ← h4 y hy i hi, prods, chunkSum, mul_sum, w2, deref_val]
    refine congrArg₂ _ rfl (sum_congr rfl fun g hg => ?_)
    have key (o) (ho : o < ws.length) : gr 6 y (fun c => bk v2.val[c * ws.length + o]! (rr i)) 0 = gr 6 y (opT V ws o) (i + 2 ^ 9 * k.val) :=
      gr_congr fun c hc => by
        rw [mul_zero, add_zero, hv2 c hc o ho _ (rr_lt hi), opT, ← rowOf_place _ hi]; congr 2; unfold place; omega
    rw [fv, w3 g (mem_range.1 hg), key _ (h.ops g (mem_range.1 hg)).1, key _ (h.ops g (mem_range.1 hg)).2]; ring
  · rintro it it' ⟨s, v, sp, T, o⟩ e' ⟨h1, _, _, h4⟩
    loop_body list.prover.Summand.on_grid_loop0.body e'
    exact ⟨_, rfl, h1, by simpa [lq] using h4⟩
theorem dot_row (a b : Slice U128) {w : ℕ → Bool → K} (la : a.val.length = 512) (lb : b.val.length = 2 ^ 9)
    (hb : ∀ i < 2 ^ 9, fv b.val i = wn w 9 i) : field.gf128.dot a b ⦃ r => fe r = VrfRefine.Rotatable.ws w 9 (fv a.val) ⦄ :=
  spec_mono (dot_spec a b (by omega)) fun r h => by
    rw [h, la, VrfRefine.Rotatable.ws]; exact sum_congr rfl fun i hi => by rw [← hb i (mem_range.1 hi), mul_comm]; rfl
theorem on_grid_spec (h : Summed S t x e ws Λ) (ht : Filled t x e V) (p : Slice arch.poly.Gf128) (lp : p.val.length = 15 + e) :
    list.prover.Summand.on_grid S t p ⦃ r => r.val.length = 3 ^ 6 ∧ ∀ y < 3 ^ 6, fv r.val y =
      gv (S.gate_weights.val.length + 1) (tA S (opT V ws) Λ) (tB S (opT V ws)) (fv p.val) 0 6 (9 + e) y ⦄ := by
  have := h.small; have := h.few; have := h.pow; have := usize_big; have := h.blocks
  have lo : S.operands.val.length = ws.length := by simp [h.cols]
  simp only [list.prover.Summand.on_grid, global_simps]
  step as ⟨s1, hs1, ls1⟩; step as ⟨b, lb, hb⟩; step as ⟨s2, hs2, ls2⟩
  have l1 : s1.val.length = 9 := by scalar_tac
  have l2 : s2.val.length = e := by scalar_tac
  step as ⟨c, lc, hc⟩
  rw [l1] at lb hb; rw [l2] at lc hc
  replace hb (i) (hi : i < 2 ^ 9) : fv b.val i = wn (from' (eqs (fv p.val)) 6) 9 i :=
    (hb i hi).trans (wn_congr (fun j hj => by rw [eqs, hs1, fv_slice _ (by omega)]; rfl) _)
  rw [hs2, fv_drop, show eqs (from' (fv p.val) 15) = from' (from' (eqs (fv p.val)) (0 + 6)) 9 by
    funext j; simp only [eqs, from', ← Nat.add_assoc]] at hc
  step as ⟨z, hz⟩; step with alloc.vec.from_elem_spec as ⟨s, hs, _⟩
  · rfl
  step as ⟨_⟩; step as ⟨n, hn⟩; step with alloc.vec.from_elem_spec as ⟨sp, hsp, _⟩
  · rfl
  step as ⟨T⟩; step as ⟨_⟩; step with alloc.vec.from_elem_spec as ⟨o, ho, _⟩
  · rfl
  refine spec_bind (chunks_spec h ht c lc s _ sp T o (by rw [hs, List.length_replicate])
    (fun y hy r => by rw [hs, replicate_at hy, hz]) (by simp [hsp, hn, lo]) (by simp [ho])) fun s' ⟨ls, hs'⟩ => ?_
  let w := from' (eqs (fv p.val)) 6
  refine spec_bind (push_each (·.val) _ (fun y (a : U128) => fe a = VrfRefine.Rotatable.ws w 9 fun i =>
    ∑ k ∈ range (2 ^ e), fv c.val k * chunkSum S (opT V ws) y k i) _ _ ?_ (by loop_done list.prover.Summand.on_grid_loop1.body))
    fun G ⟨l, g1, g2, g3⟩ => ?_
  · intro y it it' G hy e' lG
    simp only [with_capacity_val, List.length_nil] at lG
    loop_body list.prover.Summand.on_grid_loop1.body e'
    step as ⟨P, hP⟩; step as ⟨a, ha⟩
    refine spec_bind (dot_row (w := w) _ _ (by simp) (by simp [lb]) (by simpa only [deref_val] using hb)) fun d hd => ?_
    step as ⟨G', hG⟩
    exact ⟨_, _, rfl, hG, hd.trans (ws_congr (fun _ _ => rfl) fun i hi => by rw [to_slice_val, ha i hi, hP, hs' _ hy i hi])⟩
  simp only [with_capacity_val, List.nil_append] at g1
  refine index_loop _ (fun k (r : alloc.vec.Vec U128) => r.val.length = 729 ∧ ∀ y < 729, fv r.val y = fv l y + ∑ j ∈ range k,
    if gi 6 (j % 64) = y then fv c.val (j / 64) * VrfRefine.Rotatable.ws w 9 (fun i => Λ (place j i)) else 0) _ _ _ _ (by simp)
    ⟨g1 ▸ g2, by simp [g1]⟩ ?_ ?_
  · rintro j it it' r hj e' ⟨h1, h2⟩
    have hj : j.val < 2 ^ (6 + e) := by simpa [h.blocks] using hj
    have hj' : j.val < 64 * 2 ^ e := by rwa [pow_add] at hj
    loop_body list.prover.Summand.on_grid_loop2.body e'
    step as ⟨i, hi⟩; step with grid_index_spec as ⟨u, hu⟩; step as ⟨a, ha⟩
    refine spec_bind (dot_row (w := w) _ _ (by simp) (by simp [lb]) (by simpa only [deref_val] using hb)) fun d hd => ?_
    have := gi_lt 6 i.val
    step as ⟨g, hg⟩; step as ⟨i1, hi1⟩; step as ⟨g1, hg1⟩; step as ⟨g2, hg2⟩; step as ⟨g3, hg3⟩; step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, by simp [hb, h1], fun y hy => ?_⟩
    rw [hb, fv_set (by omega), sum_range_succ, ← add_assoc, ← h2 y hy, ← hi, ← hu, update_apply]
    by_cases k : y = u.val
    · rw [if_pos k, if_pos k.symm, hg3, hg2, hg, hg1, hd, hi1, k]
      exact congrArg₂ _ rfl (congrArg₂ _ rfl (ws_congr (fun _ _ => rfl) fun i hi => by rw [to_slice_val, ha, h.lin _ hj i hi]))
    · rw [if_neg k, if_neg (Ne.symm k), add_zero]
  · rintro it it' r e' ⟨h1, h2⟩
    loop_body list.prover.Summand.on_grid_loop2.body e'
    refine ⟨_, rfl, h1, fun y hy => ?_⟩
    rw [h2 y hy, fv, g3 y hy, vec_len_val, h.blocks, pow_add, sum_range_mul, gv, ws_split, ws_sum, ← sum_add_distrib,
      VrfRefine.Rotatable.ws]
    refine sum_congr rfl fun k hk => ?_
    simp only [pf_zero, sum_tabs S _ Λ (fun f => gr 6 y f _) fun c f => gr_mul .., gr_one hy, ws_add, ws_mul, ws_sum, mul_add, mul_sum]
    rw [hc k (mem_range.1 hk)]
    refine congrArg₂ _ ?_ (sum_congr rfl fun j hj => ?_)
    · simp only [← mul_sum, ← ws_mul _ 9, ← ws_sum]; rfl
    · have hj : j < 64 := mem_range.1 hj
      rw [show (j + 2 ^ 6 * k) % 64 = j by omega, show (j + 2 ^ 6 * k) / 64 = k by omega, hc k (mem_range.1 hk)]
      split_ifs
      · exact congrArg₂ _ rfl (ws_congr (fun _ _ => rfl) fun i _ => by congr 1; unfold place; omega)
      · simp [VrfRefine.Rotatable.ws]
end VrfRefine.Rotatable
