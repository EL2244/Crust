import VrfRefine.Rotatable.Proof.List.OnGrid
/-! # Tables with their first variables fixed -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset Function
open Rust
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At

/-- The list l holds the table f in m variables. -/
def Tab (l : List U128) (m : ℕ) (f : ℕ → K) : Prop := l.length = 2 ^ m ∧ ∀ i < 2 ^ m, fv l i = f i
theorem tab_fold {v : alloc.vec.Vec U128} {m k p f} (h : Tab v.val (m + 1) (pf k p f)) (t : U128) :
    list.multilinear.fold v t ⦃ r => Tab r.val m (pf (k + 1) (update p k (fe t)) f) ⦄ := by
  have : v.val.length / 2 = 2 ^ m := by rw [h.1, pow_succ]; omega
  refine spec_mono (fold_spec v t) fun r hr => ⟨hr.1.trans this, fun i hi => ?_⟩
  rw [hr.2 i (this ▸ hi), pf_update, h.2 _ (by omega), h.2 _ (by omega)]; rfl
/-- The tables of n operands and of Λ, with k variables fixed at p and m to come. -/
structure Folds (F : list.prover.Folded) (n : ℕ) (O : ℕ → ℕ → K) (Λ : ℕ → K) (k : ℕ) (p : ℕ → K) (m : ℕ) : Prop where
  (count : F.operands.val.length = n) (ops : ∀ o < n, Tab F.operands.val[o]!.val m (pf k p (O o))) (lin : Tab F.linear.val m (pf k p Λ))
variable {S : list.prover.Summand} {t : list.trace.Trace} {x : Built} {e : ℕ} {V : ℕ → ℕ → K} {ws : List ℕ} {Λ : ℕ → K}
instance : Inhabited arch.poly.Unreduced := ⟨⟨default, default, default⟩⟩
theorem pf_six (p f : ℕ → K) (c i : ℕ) : pf 6 p f (512 * c + i) = ∑ b ∈ range 64, wn (eqs p) 6 b * f (place (64 * c + b) i) := by
  rw [pf, ml, VrfRefine.Rotatable.ws]
  exact sum_congr rfl fun b hb => by have : b < 64 := mem_range.1 hb; congr 2; unfold place; omega
theorem fold_linear_spec (h : Summed S t x e ws Λ) (c : Usize) (hc : c.val < 2 ^ e) (q : Slice arch.poly.Gf128) {p} (lq : q.val.length = 64)
    (hq : ∀ i < 64, fv q.val i = wn (eqs p) 6 i) (o : alloc.vec.Vec U128) (ho : o.val.length = 512 * c.val) :
    list.prover.Summand.fold_linear S c q o ⦃ r => ∃ l, r.val = o.val ++ l ∧ l.length = 512 ∧ ∀ i < 512, fv l i = pf 6 p Λ (512 * c.val + i) ⦄ := by
  have := h.pow; have := usize_big; have := h.blocks
  simp only [list.prover.Summand.fold_linear, global_simps]
  step as ⟨u, hu⟩
  let P (k : ℕ) (s : Array arch.poly.Unreduced 512#usize) :=
    ∀ i < 512, Primitives.Sums s.val[i]! (∑ b ∈ range k, wn (eqs p) 6 b * Λ (place (64 * c.val + b) i))
  refine spec_bind (index_loop _ P (P 64) _ _ _ (by simp) (fun i hi => by rwa [Array.repeat_val, replicate_at (n := (512#usize).val) hi]) ?_ ?_)
    fun s hs => push_each (fun v : alloc.vec.Vec U128 => v.val) _ (fun i (a : U128) => fe a = pf 6 p Λ (512 * c.val + i)) _ _ ?_
      (by loop_done list.prover.Summand.fold_linear_loop1.body)
  · intro b it it' s hb e' hs
    have hb : b.val < 64 := by simpa using hb
    have hb' : 64 * c.val + b.val < 2 ^ (6 + e) := by rw [pow_add]; omega
    loop_body list.prover.Summand.fold_linear_loop0.body e'
    step as ⟨i, hi⟩; step as ⟨j, hj⟩; step as ⟨v, hv⟩
    rw [show j.val = 64 * c.val + b.val by omega] at hv
    refine spec_bind (write_loop (fun v : Array arch.poly.Unreduced 512#usize => v.val) _ (fun i y => Primitives.Sums y (∑ b ∈ range (b.val + 1), wn (eqs p) 6 b * Λ (place (64 * c.val + b) i)))
      _ s (by simp) ?_ (by loop_done list.prover.Summand.fold_linear_loop0_loop0.body)) fun s' hs' => (spec_ok _).2 ⟨_, rfl, hs'.2⟩
    intro i it it' y hi e _ ey
    loop_body list.prover.Summand.fold_linear_loop0_loop0.body e
    step as ⟨a, back, ha, hback⟩; step as ⟨g, hg⟩; step as ⟨g1, hg1⟩
    have := hs i hi
    rw [← ey, ← ha] at this
    step as ⟨a', ha'⟩
    exact ⟨_, _, rfl, hback _, by rwa [sum_range_succ, ← hq _ hb, ← h.lin _ hb' _ hi, ← hv, fv, fv, ← hg, ← hg1]⟩
  · intro it it' s e' h
    loop_body list.prover.Summand.fold_linear_loop0.body e'
    exact ⟨_, rfl, h⟩
  · intro i it it' y hi e' ly
    have hi : i.val < 512 := by simpa using hi
    loop_body list.prover.Summand.fold_linear_loop1.body e'
    step as ⟨a, ha⟩
    have := hs i hi
    rw [← ha] at this
    step as ⟨g, hg⟩; step as ⟨y', hy⟩
    exact ⟨_, _, rfl, hy, by rw [hg, pf_six]⟩
theorem by_operand_spec (h : Summed S t x e ws Λ) (ht : Filled t x e V) (n : Usize) (hn : n.val = ws.length) (c : Usize) (hc : c.val < 2 ^ e)
    (y : alloc.vec.Vec (Array Blk 65#usize)) (ly : y.val.length = ws.length) (v) :
    list.prover.Summand.fold_chunks_loop1_loop0 ⟨0#usize, 64#usize⟩ S.operands t n y v c ⦃ y' _ => y'.val.length = ws.length ∧
      ∀ o < ws.length, ∀ b < 64, ∀ i < 512, bk y'.val[o]!.val[b]! i = V ws[o]! (512 * (64 * c.val + b) + i) ⦄ := by
  have := h.few; have := h.pow; have := usize_big
  refine index_loop _ (fun k (z : alloc.vec.Vec (Array Blk 65#usize) × alloc.vec.Vec Blk) => z.1.val.length = ws.length ∧
    ∀ o < ws.length, ∀ b < k, ∀ i < 512, bk z.1.val[o]!.val[b]! i = V ws[o]! (512 * (64 * c.val + b) + i)) _ _ _ _ (by simp)
    ⟨ly, by simp⟩ ?_ ?_
  · rintro b it it' ⟨y, v⟩ hb e' ⟨h1, h2⟩
    have hb : b.val < 64 := by simpa using hb
    dsimp only at h1 h2
    loop_body list.prover.Summand.fold_chunks_loop1_loop0.body e'
    step as ⟨v1, hv1⟩; step as ⟨i, hi⟩; step as ⟨j, hj⟩
    refine spec_bind (trace_read_spec ht j (by rw [pow_add]; omega) _ ws h.kept (by simp [h.cols]) v1 (by simp [hv1]; omega))
      fun v2 ⟨m, m1, m2, m3⟩ => ?_
    rw [hv1, List.nil_append] at m1
    refine spec_bind (write_loop (·.val) _ (fun o (a : Array Blk 65#usize) => a.val = y.val[o]!.val.set b.val m[o]!) _ y (by omega) ?_
      (by loop_done list.prover.Summand.fold_chunks_loop1_loop0_loop0.body)) fun y' hy' =>
        (spec_ok _).2 ⟨_, rfl, hy'.1.trans h1, fun o ho k hk i hi => ?_⟩
    · intro o it it' z ho e lz ez
      have : v2.val.length = ws.length := m1 ▸ m2
      loop_body list.prover.Summand.fold_chunks_loop1_loop0_loop0.body e
      step as ⟨g, hg⟩; step as ⟨a, back, ha, hback⟩; step as ⟨a', ha'⟩
      exact ⟨_, _, rfl, hback _, by rw [ha', ha, ez, hg, m1]⟩
    · rw [hy'.2 o (hn ▸ ho), set_at (by simp; omega)]
      split_ifs with k'
      · rw [m3 o ho i hi, k']; congr 3; omega
      · exact h2 o ho k (by omega) i hi
  · rintro it it' ⟨y, v⟩ e' h
    loop_body list.prover.Summand.fold_chunks_loop1_loop0.body e'
    exact ⟨_, rfl, h⟩
/-- The first 512 k entries of a table. -/
def Begun (l : List U128) (k : ℕ) (f : ℕ → K) : Prop := l.length = 512 * k ∧ ∀ i < 512 * k, fv l i = f i
theorem Begun.append {l m : List U128} {k f} (h : Begun l k f) (lm : m.length = 512) (hm : ∀ i < 512, fv m i = f (512 * k + i)) :
    Begun (l ++ m) (k + 1) f := by
  refine ⟨by simp [h.1, lm, Nat.mul_succ], fun i hi => ?_⟩
  rw [fv, append_at, h.1]; split_ifs with c
  · exact h.2 i c
  · exact (hm _ (by omega)).trans (by congr 1; omega)
theorem fold_chunks_spec (h : Summed S t x e ws Λ) (ht : Filled t x e V) (p : Slice arch.poly.Gf128) (lp : 6 ≤ p.val.length) (F) :
    list.prover.Summand.fold_chunks S t p F ⦃ F' => Folds F' ws.length (opT V ws) Λ 6 (fv p.val) (9 + e) ⦄ := by
  have := h.pow; have := usize_big; have := h.few
  have lo : S.operands.val.length = ws.length := by simp [h.cols]
  simp only [list.prover.Summand.fold_chunks, global_simps]
  step as ⟨s, hs, ls⟩; step as ⟨q, lq, hq⟩
  have l0 : s.val.length = 6 := by scalar_tac
  rw [l0] at lq hq
  replace hq (i) (hi : i < 64) : fv q.val i = wn (eqs (fv p.val)) 6 i :=
    (hq i hi).trans (wn_congr (fun j hj => by rw [eqs, hs, fv_slice _ (by omega), zero_add]; rfl) _)
  step as ⟨C, hC⟩; step as ⟨T⟩; step as ⟨z⟩; step with alloc.vec.from_elem_spec as ⟨y, hy, _⟩
  · exact clone_array _ (fun _ => rfl) _
  step as ⟨v, hv⟩; step with alloc.vec.Vec.resize_spec as ⟨v1, hv1⟩
  · obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := arch.poly.Gf128.Insts.CoreCloneClone.clone)
      (s := (alloc.vec.Vec.new U128).slice) fun _ _ => rfl)
    simp only [alloc.vec.CloneVec.clone, e, bind_tc_ok, ← h]
  rw [deref_val] at hC
  refine spec_bind (write_loop (·.val) _ (fun _ (a : alloc.vec.Vec U128) => a.val = []) _ v1 (by simp [hv1]) ?_
    (by loop_done list.prover.Summand.fold_chunks_loop0.body)) fun v2 ⟨l2, hv2⟩ => ?_
  · intro o it it' z ho e lz _
    have : v1.val.length = S.operands.val.length := by simp [hv1]
    loop_body list.prover.Summand.fold_chunks_loop0.body e
    step as ⟨a, back, ha, hback⟩; step as ⟨a', ha'⟩
    exact ⟨_, _, rfl, hback _, ha'⟩
  step as ⟨n, hn⟩
  have hn : n.val = 2 ^ e := by rw [hn, vec_len_val, h.blocks, pow_add]; omega
  let P (k : ℕ) (a : alloc.vec.Vec (alloc.vec.Vec U128)) (b : alloc.vec.Vec U128) := a.val.length = ws.length ∧
    (∀ o < ws.length, Begun a.val[o]!.val k (pf 6 (fv p.val) (opT V ws o))) ∧ Begun b.val k (pf 6 (fv p.val) Λ)
  refine spec_bind (index_loop _ (fun k (z : _ × _ × _ × alloc.vec.Vec (Array Blk 65#usize) × _) => P k z.1 z.2.1 ∧
    z.2.2.2.1.val.length = ws.length) (fun z => P (2 ^ e) z.1 z.2) _ _ _ (by simp)
    ⟨⟨by simp [l2, hv1, lo], fun o ho => by rw [hv2 o (by simpa [lo] using ho)]; simp [Begun], by simp [Begun, hv]⟩, by simp [hy, lo]⟩ ?_ ?_)
    fun ⟨a, b⟩ ⟨h1, h2, h3⟩ => (spec_ok _).2 ⟨h1, fun o ho => by rw [Tab, pow_add]; exact h2 o ho, by rw [Tab, pow_add]; exact h3⟩
  · rintro c it it' ⟨a, b, T, y, v⟩ hc e' ⟨⟨h1, h2, h3⟩, h4⟩
    dsimp only at h1 h2 h3 h4
    loop_body list.prover.Summand.fold_chunks_loop1.body e'
    refine spec_bind (by_operand_spec h ht _ (by simp [lo]) c (hn ▸ hc) y h4 v) fun ⟨y', v'⟩ ⟨ly, hy'⟩ => ?_
    let Q (k : ℕ) (z : alloc.vec.Vec (alloc.vec.Vec U128) × list.bitslice.Tables) := z.1.val.length = ws.length ∧ ∀ o < ws.length,
      Begun z.1.val[o]!.val (if o < k then c.val + 1 else c.val) (pf 6 (fv p.val) (opT V ws o))
    refine spec_bind (index_loop _ Q (Q ws.length) _ _ _ (by simp) ⟨h1, h2⟩ ?_ ?_) fun ⟨a', T'⟩ ⟨k1, k2⟩ => ?_
    · rintro o it it' ⟨a, T⟩ ho e ⟨k1, k2⟩
      have ho : o.val < ws.length := by simpa [lo] using ho
      dsimp only at k1 k2 ly hy'
      loop_body list.prover.Summand.fold_chunks_loop1_loop1.body e
      step as ⟨w, hw⟩; step as ⟨w', hw', lw'⟩; step as ⟨u, T', hu⟩; step as ⟨r, back, hr, hback⟩
      have := k2 o ho
      rw [if_neg (lt_irrefl _), ← hr] at this
      refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp [this.1]; omega)) fun r' hr' =>
        (spec_ok _).2 ⟨_, rfl, by simp [hback, k1], fun j hj => ?_⟩
      simp only [hback, set_at (k1 ▸ ho)]
      split_ifs with c1 c2 c2
      · rw [hr', c1]
        refine this.append (by simp) fun i hi => ?_
        rw [to_slice_val, hu i hi, comb, lq, pf_six]
        exact sum_congr rfl fun b hb => by
          have hb : b < 64 := mem_range.1 hb
          rw [hq b hb, hw', slice_at' _ (by simpa using hb), zero_add, to_slice_val, hw, hy' _ ho b hb _ (rr_lt hi), opT, rowOf_place _ hi]
      · omega
      · simpa [show j < o.val by omega] using k2 j hj
      · simpa [show ¬ j < o.val by omega] using k2 j hj
    · rintro it it' ⟨a, T⟩ e h
      loop_body list.prover.Summand.fold_chunks_loop1_loop1.body e
      exact ⟨_, rfl, by simpa [lo] using h⟩
    refine spec_bind (fold_linear_spec h c (hn ▸ hc) _ (by simp [lq]) (by simpa only [deref_val] using hq) b h3.1)
      fun b' ⟨l, m1, m2, m3⟩ => (spec_ok _).2 ⟨_, rfl, ⟨k1, fun o ho => by simpa [ho] using k2 o ho, m1 ▸ h3.append m2 m3⟩, ly⟩
  · rintro it it' ⟨a, b, T, y, v⟩ e' ⟨h, _⟩
    loop_body list.prover.Summand.fold_chunks_loop1.body e'
    exact ⟨_, rfl, hn ▸ h⟩
theorem factors_spec {n O k p F} (h : Wired S n) (hF : Folds F n O Λ k p 0) : list.prover.Summand.factors S F ⦃ l r =>
    l.val.length = S.gate_weights.val.length ∧ r.val.length = S.gate_weights.val.length ∧ ∀ g < S.gate_weights.val.length,
      fv l.val g = fv S.gate_weights.val g * pf k p (O (go S g 0)) 0 ∧ fv r.val g = pf k p (O (go S g 1)) 0 ⦄ := by
  refine index_loop _ (fun j (z : alloc.vec.Vec U128 × alloc.vec.Vec U128) => z.1.val.length = j ∧ z.2.val.length = j ∧ ∀ g < j,
    fv z.1.val g = fv S.gate_weights.val g * pf k p (O (go S g 0)) 0 ∧ fv z.2.val g = pf k p (O (go S g 1)) 0) _ _ _ _ (by simp)
    ⟨rfl, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨l, r⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < S.gate_weights.val.length := by simpa using hi
    obtain ⟨g0, g1⟩ := h.2 i hi
    have := h.1; have := hF.count; have := S.gate_weights.property
    obtain ⟨a1, a2⟩ := hF.ops _ g0; obtain ⟨b1, b2⟩ := hF.ops _ g1
    dsimp only at h1 h2 h3
    loop_body list.prover.Summand.factors_loop.body e
    step as ⟨a, ha⟩; step as ⟨u, hu⟩; step as ⟨v, hv⟩
    have eu : u.val = go S i 0 := by rw [hu, ha]; rfl
    have ev : v.val = go S i 1 := by rw [hv, ha]; rfl
    step as ⟨g, hg⟩; step as ⟨c, hc⟩
    rw [← eu, ← hc] at a1 a2
    step as ⟨c0, hc0⟩; step as ⟨y, hy⟩; step as ⟨l', hl⟩; step as ⟨d, hd⟩
    rw [← ev, ← hd] at b1 b2
    step as ⟨d0, hd0⟩; step as ⟨r', hr⟩
    refine ⟨_, rfl, by simp [hl, h1], by simp [hr, h2], fun j hj => ?_⟩
    simp only [hl, hr, fv_push, h1, h2, update_apply]
    split_ifs with c
    · rw [c, ← eu, ← ev, ← a2 0 (by simp), ← b2 0 (by simp), hy, hg, hc0, hd0]; exact ⟨rfl, rfl⟩
    · exact h3 j (by omega)
  · rintro it it' ⟨l, r⟩ e h
    loop_body list.prover.Summand.factors_loop.body e
    exact ⟨_, rfl, by simpa using h⟩
end VrfRefine.Rotatable
