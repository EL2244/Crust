import VrfRefine.Rotatable.Proof.List.Multilinear
import VrfRefine.Rotatable.Proof.List.Model
/-! # The weights of a claim -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset Function
open Rust
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At

/-- A list of words as weights of wires. -/
def wt (l : List U128) : Wire → K := fun n => fv l n.val
theorem wt_set {l : List U128} {i : ℕ} (h : i < l.length) (b : l.length ≤ 2 ^ 18) (x : U128) :
    wt (l.set i x) = update (wt l) (wr i) (fe x) := by
  funext n
  simp only [wt, fv_set h, update_apply, Fin.ext_iff, wr_val (h.trans_le b)]
theorem wt_wr {l : List U128} {i : ℕ} (h : i < 2 ^ 18) : wt l (wr i) = fv l i := by rw [wt, wr_val h]
theorem cast32 (x : U32) : (UScalar.cast .Usize x).val = x.val := by scalar_tac
theorem weight_add_spec (s : Slice arch.poly.Gf128) (w : U32) (x) (h : w.val < s.val.length) (b : s.val.length ≤ 2 ^ 18) :
    list.weights.add s w x ⦃ r => r.val.length = s.val.length ∧ wt r.val = wt s.val + Pi.single (wr w.val) (fe x) ⦄ := by
  have := cast32 w
  simp only [list.weights.add, lift, bind_tc_ok]
  step as ⟨g, hg⟩; step as ⟨y, hy⟩; step as ⟨r, hr⟩
  rw [hr, this, wt_set h b, hy, hg, this]
  refine ⟨by simp, funext fun n => ?_⟩
  by_cases c : n = wr w.val
  · simp [c, wt_wr (h.trans_le b), fv]
  · simp [c]
theorem weight_take_spec (s : Slice arch.poly.Gf128) (w : U32) (h : w.val < s.val.length) (b : s.val.length ≤ 2 ^ 18) :
    list.weights.take s w ⦃ x r => fe x = wt s.val (wr w.val) ∧ r.val.length = s.val.length ∧ wt r.val = update (wt s.val) (wr w.val) 0 ⦄ := by
  have := cast32 w
  simp only [list.weights.take, lift, bind_tc_ok]
  step as ⟨g, hg⟩; step as ⟨y, hy⟩; step as ⟨r, hr⟩
  rw [hr, this, wt_set h b, hy, hg, this, wt_wr (h.trans_le b)]
  exact ⟨rfl, by simp, rfl⟩
instance : Inhabited list.circuit.Node := ⟨⟨default, default, default, default⟩⟩
instance : Inhabited list.circuit.Layer := ⟨⟨default, default⟩⟩
theorem nats_at {ty} (l : List (UScalar ty)) {i : ℕ} (h : i < l.length) : (nats l)[i]! = l[i]!.val := map_at _ h
variable {c : list.circuit.Circuit} {rows keys top : ℕ} {x : Built}
theorem Holds.length (h : Holds c rows keys top x) : c.nodes.val.length = x.1.length := by simp [← h.nodes]
theorem Holds.node (h : Holds c rows keys top x) {n : ℕ} (hn : n < x.1.length) : nodeOf c.nodes.val[n]! = x.1[n]! := by
  rw [← h.nodes, map_at _ (h.length ▸ hn)]
theorem Holds.layer (h : Holds c rows keys top x) {d : ℕ} (hd : d ≤ top) :
    nats c.layers.val[d]!.ands.val = gatesAt x.1 3 d ∧ nats c.layers.val[d]!.xors.val = gatesAt x.1 2 d := by
  have : d < c.layers.val.length := by rw [h.layers]; omega
  rw [getElem!_pos c.layers.val d this]; exact h.gates d this
/-- Gate i of a list of gates, with its operands. -/
theorem Holds.gate (h : Holds c rows keys top x) {k d i : ℕ} {l : List U32} (hl : nats l = gatesAt x.1 k d) (hk : 2 ≤ k)
    (hi : i < l.length) : let g := (gatesAt x.1 k d)[i]!
    l[i]!.val = g ∧ g < x.1.length ∧ x.1[g]!.kind = k ∧ x.1[g]!.depth = d ∧ c.nodes.val[g]!.left.val = x.1[g]!.left ∧
      c.nodes.val[g]!.right.val = x.1[g]!.right ∧ x.1[g]!.left < x.1.length ∧ x.1[g]!.right < x.1.length := by
  intro g
  have hi' : i < (gatesAt x.1 k d).length := by rw [← hl]; simpa using hi
  obtain ⟨a, b, e⟩ := mem_gatesAt.1 (show g ∈ gatesAt x.1 k d by simp only [g, getElem!_pos (gatesAt x.1 k d) i hi']; exact List.getElem_mem _)
  have := h.formed.gate a (by omega)
  exact ⟨by rw [← nats_at l hi, hl], a, b, e, by rw [← h.node a]; rfl, by rw [← h.node a]; rfl, by omega, by omega⟩
theorem on_outputs_spec (h : Holds c rows keys top x) (t : Slice arch.poly.Gf128) (ht : t.val.length = x.2.length) :
    list.weights.on_outputs c t ⦃ r => r.val.length = x.1.length ∧
      wt r.val = ∑ i ∈ range x.2.length, Pi.single (wr x.2[i]!) (fv t.val i) ⦄ := by
  have := h.formed.small
  have lo : c.outputs.val.length = x.2.length := by simp [← h.outputs]
  unfold list.weights.on_outputs
  step as ⟨z, hz⟩
  step with alloc.vec.from_elem_spec as ⟨v, hv, _⟩
  · rfl
  refine index_loop _ (fun k (r : alloc.vec.Vec U128) => r.val.length = x.1.length ∧
    wt r.val = ∑ i ∈ range k, Pi.single (wr x.2[i]!) (fv t.val i)) _ _ _ _ (by simp)
    ⟨by simp [hv, h.length], funext fun n => by simp [wt, hv, fv_replicate _ hz]⟩ ?_ ?_
  · rintro i it it' s hi e ⟨hl, hs⟩
    have hi : i.val < x.2.length := by simpa [lo] using hi
    loop_body list.weights.on_outputs_loop.body e
    simp only [alloc.vec.Vec.deref_mut]
    step as ⟨o, ho⟩; step as ⟨g, hg⟩
    have eo : o.val = x.2[i.val]! := by rw [ho, ← nats_at _ (by omega), h.outputs]
    have := h.outs o.val (by simp [eo, hi])
    refine spec_bind (weight_add_spec _ _ _ (hl ▸ this) (hl ▸ h.formed.small)) fun r ⟨h1, h2⟩ => (spec_ok _).2 ⟨_, rfl, h1.trans hl, ?_⟩
    rw [sum_range_succ, ← hs, ← eo, fv, ← hg]; exact h2
  · rintro it it' s e hs
    loop_body list.weights.on_outputs_loop.body e
    exact ⟨_, rfl, by simpa [lo] using hs⟩
variable {R J : Type} {row : ℕ → Option R} {key : ℕ → Option J} {ρ : ℕ → R} {κ : ℕ → J}
local notation "C" => circuitOf row key top (Prod.fst x) (Prod.snd x)
theorem take_layer_spec (h : Holds c rows keys top x) (G : Good row key ρ κ rows keys top x) (d : Usize) (hd : d.val ≤ top)
    (s : Slice arch.poly.Gf128) (hs : s.val.length = x.1.length) : list.weights.take_layer c d s ⦃ g r =>
      g.val.length = (gatesAt x.1 3 d.val).length ∧
      (∀ i < g.val.length, fv g.val i = (C).pass d.val (wt s.val) (wr (gatesAt x.1 3 d.val)[i]!)) ∧
      r.val.length = x.1.length ∧ wt r.val = (C).rest d.val (wt s.val) ⦄ := by
  have := h.formed.small; have := h.layers; have := h.length; have := usize_big
  obtain ⟨la, lx⟩ := h.layer hd
  unfold list.weights.take_layer
  step as ⟨L, hL⟩
  rw [← hL] at la lx
  have nx : L.xors.val.length = (gatesAt x.1 2 d.val).length := by simp [← lx]
  have na : L.ands.val.length = (gatesAt x.1 3 d.val).length := by simp [← la]
  have : list.weights.take_layer_loop0 ⟨0#usize, L.xors.len⟩ c.nodes s L.xors ⦃ r => r.val.length = x.1.length ∧
      wt r.val = (C).pass d.val (wt s.val) ⦄ := by
    rw [G.pass_eq _ (wt s.val) fun n hn => fv_ge (hs ▸ hn)]
    refine index_loop _ (fun k (r : Slice U128) => r.val.length = x.1.length ∧
      wt r.val = (((gatesAt x.1 2 d.val).map wr).drop (L.xors.val.length - k)).foldr (C).give (wt s.val)) _ _ _ _ (by simp)
      ⟨hs, by simp [nx]⟩ ?_ ?_
    · rintro i it it' r hi e ⟨hl, hr⟩
      have hi : i.val < L.xors.val.length := by simpa using hi
      loop_body list.weights.take_layer_loop0.body e
      step as ⟨i2, h2⟩; step as ⟨j, hj⟩; step as ⟨w, hw⟩
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h.gate lx le_rfl (show j.val < _ by scalar_tac)
      rw [← g1, ← hw] at g2 g3 g4 g5 g6 g7 g8
      have := cast32 w
      step as ⟨n, hn⟩
      rw [this] at hn; rw [← hn] at g5 g6
      step with weight_take_spec as ⟨a, r1, ha, l1, h1⟩; step with weight_add_spec as ⟨r2, l2, h2'⟩
      step with weight_add_spec as ⟨r3, l3, h3⟩
      refine ⟨_, rfl, by omega, ?_⟩
      have ej : L.xors.val.length - (i.val + 1) = j.val := by scalar_tac
      rw [ej, List.drop_eq_getElem_cons (by simp; scalar_tac), List.foldr_cons, show j.val + 1 = L.xors.val.length - i.val by scalar_tac,
        ← hr, List.getElem_map, ← getElem!_pos, ← g1, ← hw, Circuit.give, G.gate_gate g2 (by omega), if_pos g3, h3, h2', h1, ha, g5, g6]
      simp [add_assoc, ← Pi.single_smul']
    · rintro it it' r e hr
      loop_body list.weights.take_layer_loop0.body e
      exact ⟨_, rfl, by simpa using hr⟩
  step with this as ⟨s1, l1, h1⟩
  refine index_loop _ (fun k (r : Slice U128 × alloc.vec.Vec U128) => r.2.val.length = k ∧
    (∀ i < k, fv r.2.val i = wt s1.val (wr (gatesAt x.1 3 d.val)[i]!)) ∧ r.1.val.length = x.1.length ∧
    wt r.1.val = fun n => if n ∈ ((gatesAt x.1 3 d.val).map wr).take k then 0 else wt s1.val n) _ _ _ _ (by simp) (by simp [l1]) ?_ ?_
  · rintro i it it' ⟨r, g⟩ hi e ⟨lg, hg, hl, hr⟩
    have hi : i.val < L.ands.val.length := by simpa using hi
    have := gatesAt_length x.1 3 d.val
    dsimp only at lg hg hl hr
    loop_body list.weights.take_layer_loop1.body e
    step as ⟨w, hw⟩
    obtain ⟨g1, g2, -⟩ := h.gate la (by omega) hi
    rw [← hw] at g1
    step with weight_take_spec as ⟨a, r1, ha, l1, h1⟩; step as ⟨g', hg'⟩
    have hi' : i.val < ((gatesAt x.1 3 d.val).map wr).length := by simp; omega
    have ew : ((gatesAt x.1 3 d.val).map wr)[i.val] = wr w.val := by rw [List.getElem_map, g1, getElem!_pos]
    refine ⟨_, rfl, by simp [hg', lg], fun j hj => ?_, by simp only; omega, funext fun n => ?_⟩
    · simp only [hg', fv_push, lg, update_apply]
      split_ifs with k
      · rw [ha, hr, k, ← g1]
        refine if_neg fun m => ?_
        have := (G.map_lt 3 d.val).rel_of_mem_take_of_mem_drop m (show wr w.val ∈ List.drop i.val _ by
          rw [List.drop_eq_getElem_cons hi', ew]; exact .head _)
        exact lt_irrefl _ this
      · exact hg j (by omega)
    · simp only [h1, hr, update_apply, List.take_succ_eq_append_getElem hi', ew, List.mem_append, List.mem_singleton]
      by_cases k : n = wr w.val <;> simp [k]
  · rintro it it' ⟨r, g⟩ e ⟨lg, hg, hl, hr⟩
    loop_body list.weights.take_layer_loop1.body e
    have lg : g.val.length = (gatesAt x.1 3 d.val).length := by simpa [na] using lg
    refine ⟨_, rfl, lg, fun i hi => h1 ▸ hg i (by simp; omega), hl, hr.trans ?_⟩
    rw [List.take_of_length_le (by simp [na]), h1, ← G.ands_eq]; funext n; unfold Circuit.rest; congr
theorem add_operands_spec (h : Holds c rows keys top x) (G : Good row key ρ κ rows keys top x) (d : Usize) (hd : d.val ≤ top)
    (s g p : Slice arch.poly.Gf128) (a b) (hs : s.val.length = x.1.length) {w : Wire → K}
    (lg : g.val.length = (gatesAt x.1 3 d.val).length) (hg : ∀ i < g.val.length, fv g.val i = (C).pass d.val w (wr (gatesAt x.1 3 d.val)[i]!))
    {m : ℕ} (hm : m = Nat.clog 2 (gatesAt x.1 3 d.val).length) (lp : p.val.length = m) (y : Fin m → K) (hy : ∀ k, y k = fv p.val k) :
    list.weights.add_operands c d s g p a b ⦃ r => r.val.length = x.1.length ∧ wt r.val = wt s.val + ∑ i, Sumcheck.eqw y i •
      (fe a • ((C).factors d.val w (Vrf.Transparency.num i)).1 + fe b • ((C).factors d.val w (Vrf.Transparency.num i)).2) ⦄ := by
  have := h.formed.small; have := h.layers; have := h.length; have := gatesAt_length x.1 3 d.val
  have m1 : (gatesAt x.1 3 d.val).length ≤ 2 ^ m := hm ▸ Nat.le_pow_clog (by omega) _
  have m2 : m ≤ 18 := hm ▸ (Nat.clog_le_iff_le_pow (by omega)).2 (by omega)
  obtain ⟨la, -⟩ := h.layer hd
  unfold list.weights.add_operands
  step as ⟨L, hL⟩; step as ⟨q, lq, hq⟩
  rw [← hL] at la; rw [lp] at lq hq
  have na : L.ands.val.length = (gatesAt x.1 3 d.val).length := by simp [← la]
  refine index_loop _ (fun k (r : Slice U128) => r.val.length = x.1.length ∧ wt r.val = wt s.val +
    ∑ i ∈ range k, fv q.val i • (fe a • ((C).factors d.val w i).1 + fe b • ((C).factors d.val w i).2)) _ _ _ _ (by simp) (by simp [hs]) ?_ ?_
  · rintro i it it' r hi e ⟨hl, hr⟩
    have hi : i.val < L.ands.val.length := by simpa using hi
    loop_body list.weights.add_operands_loop.body e
    step as ⟨u, hu⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h.gate la (by omega) hi
    have := cast32 u
    step as ⟨n, hn⟩
    rw [this, hu, g1] at hn; rw [← hn] at g5 g6
    step as ⟨e1, he1⟩; step as ⟨t1, ht1⟩; step as ⟨t2, ht2⟩; step as ⟨t3, ht3⟩; step with weight_add_spec as ⟨r1, l1, h1⟩
    step as ⟨e2, he2⟩; step as ⟨t5, ht5⟩; step with weight_add_spec as ⟨r2, l2, h2⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [sum_range_succ, ← add_assoc, ← hr, G.factors_eq, if_pos (by omega), h2, h1, ht5, ht3, ht1, ht2, he1, he2, g5, g6]
    simp only [← hg i.val (by omega)]
    simp only [fv, smul_add, ← Pi.single_smul', smul_eq_mul, add_assoc, mul_one]
    congr 3 <;> ring
  · rintro it it' r e ⟨hl, hr⟩
    loop_body list.weights.add_operands_loop.body e
    refine ⟨_, rfl, hl, hr.trans ?_⟩
    congr 1; funext n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_cube, ← sum_subset (range_subset_range.2 m1)]
    · refine sum_congr (by simp [na]) fun i hi => ?_
      have hi : i < 2 ^ m := (mem_range.1 hi).trans_le m1
      rw [num_vtx hi, eqw_vtx, hq i hi, wn_congr fun k hk => show eqs (read y) k = eqs (fv p.val) k by simp [eqs, Bytes.read, hk, hy]]
    · intro i hi hn
      simp [num_vtx (mem_range.1 hi), G.factors_eq, show ¬ i < (gatesAt x.1 3 d.val).length by simpa using hn]
theorem nth_at {A : Type} (v : A → K) {l : List A} {i : ℕ} (h : i < l.length) : nth v l i = v l[i] := by simp [nth, h]
theorem key_part_spec {A : Type} {I : vole.ring.Ring A} {v deg} (hI : Graded I v deg) (h : Holds c rows keys top x)
    (s : Slice arch.poly.Gf128) (hs : s.val.length = x.1.length) (k : Slice A) (lk : keys ≤ k.val.length) (dk : ∀ a ∈ k.val, deg a ≤ 1) :
    list.weights.key_part I c s k ⦃ r => v r = wt s.val (wr (rows + keys)) +
      ∑ i ∈ range keys, nth v k.val i * wt s.val (wr (rows + i)) ∧ deg r ≤ 1 ⦄ := by
  have := h.formed.small; have := h.formed.long; have := h.rowBits; have hk := h.keyBits; have := usize_big
  unfold list.weights.key_part
  step as ⟨i, hi⟩; step as ⟨g, hg⟩; step with Graded.constant hI as ⟨z, hz, dz⟩
  refine index_loop _ (fun j r => v r = wt s.val (wr (rows + keys)) + ∑ i ∈ range j, nth v k.val i * wt s.val (wr (rows + i)) ∧
    deg r ≤ 1) _ _ _ _ (by simp) ⟨by simp [hz, hg, wt_wr (show rows + keys < _ by omega), fv, show i.val = rows + keys by omega], by omega⟩ ?_ ?_
  · rintro j it it' r hj e ⟨hr, dr⟩
    loop_body list.weights.key_part_loop.body e
    step with Slice.index_usize_spec as ⟨t, ht⟩; step as ⟨i2, h2⟩; step as ⟨g, hg⟩
    have := dk t (ht ▸ List.getElem_mem _)
    step with Graded.scale hI as ⟨t1, h1, d1⟩; step with Graded.plus hI as ⟨t2, h2', d2⟩
    refine ⟨_, rfl, ?_, by omega⟩
    rw [sum_range_succ, ← add_assoc, ← hr, h2', h1, nth_at v (by omega), ht, hg, wt_wr (by omega), show i2.val = rows + j.val by omega]; rfl
  · rintro it it' r e hr
    loop_body list.weights.key_part_loop.body e
    exact ⟨_, rfl, hk ▸ hr⟩
end VrfRefine.Rotatable
