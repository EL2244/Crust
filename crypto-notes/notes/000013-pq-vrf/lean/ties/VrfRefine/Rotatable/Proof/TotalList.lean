import VrfRefine.Rotatable.Proof.List.Says
/-! # The prover of the list proof on rows that may be false -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset Function
open Rust
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At

variable {cap : ℕ} {g : Table cap} {z : Size} {s₀ : vole.channel.Sender} {j : ℕ}
theorem talk_congr {h} {m m' : ℕ → Fin 2 → K} (e : ∀ i ≤ j, m i = m' i) : talk g z h m j = talk g z h m' j := by
  induction j with
  | zero => rw [talk, talk, e 0 le_rfl]
  | succ j ih => rw [talk, talk, e _ le_rfl, ih fun i hi => e i (by omega)]
variable (g z s₀) in
/-- The sender has sent some messages before step j. -/
def Sent (s : vole.channel.Sender) (j : ℕ) : Prop := ∃ m, Told g z m s₀ s j
/-- The message of step j is still free. -/
theorem Sent.next {s} (h : Sent g z s₀ s j) (v) : ∃ m, Told g z m s₀ s j ∧ m j = v := by
  obtain ⟨m, h⟩ := h
  refine ⟨update m j v, { h with digest := ?_, sent := fun k hk => update_of_ne hk.ne v m ▸ h.sent k hk }, update_self ..⟩
  cases j
  · exact h.digest
  · exact h.digest.trans (congrArg (·.1.1) (talk_congr fun i hi => (update_of_ne (by omega) ..).symm))
variable [Y : Ext] (hX : Computes Y g)
include hX
theorem Sent.two {s a} (h : Sent g z s₀ s j) (e : z.steps[j]? = some a) (n : a.size = 2) (x y) :
    vole.channel.Sender.send_two s x y ⦃ _ s' => Sent g z s₀ s' (j + 1) ⦄ :=
  let ⟨m, h, v⟩ := h.next _; spec_mono (send_two_spec hX h e n x y v) fun _ k => ⟨m, k.2⟩
theorem any_rounds {d : Fin z.top} {G A B} (e : ∀ k : Fin z.ν, z.steps[j + k]? = some (.row d k)) :
    Rounds G A B z.ν fun k c t => c.point.val.length = z.ν ∧ Sent g z s₀ t (j + k) where
  length h := h.1
  round k c t x n hn := by
    rintro ⟨h1, h2⟩ - - -
    obtain ⟨q, q0, q2, q1⟩ : ∃ q : ℕ → K, q 0 = fv x.val 0 ∧ q 2 = fv x.val 2 ∧ q 1 = if fv c.point.val k = 0 then fv x.val 1 else
      (fe c.value - (1 - fv c.point.val k) * fv x.val 0) / fv c.point.val k := ⟨fun i => if i = 1 then _ else fv x.val i, rfl, rfl, rfl⟩
    obtain ⟨m, h2, v⟩ := h2.next _
    refine spec_mono (round_spec hX h2 (e ⟨k.val, by omega⟩) rfl c k (by omega) x q rfl (fun r => ?_) q0.symm
      (fun r => by rw [q1, if_pos r]) q2.symm v) fun ⟨τ, c', t'⟩ ⟨_, p2, _, p4⟩ => ⟨p2, by simp [show c'.point.val = _ from p2, h1], m, p4⟩
    rw [q1, if_neg r, q0]; field_simp; ring
variable {T R J : Type} {L : Lists K (Empty ⊕ T) R J Wire z} {s : L.St} {c : list.circuit.Circuit} {rows keys e : ℕ} {x : Built}
  {row : ℕ → Option R} {key : ℕ → Option J} {ρ : ℕ → R} {κ : ℕ → J} {t : list.trace.Trace} {rw : list.rows.Rows} {tab : ℕ → ℕ → F2}
  (h : Holds c rows keys z.top x) (G : Good row key ρ κ rows keys z.top x) (hC : L.circuit s = circuitOf row key z.top x.1 x.2)
  (hs : Sliced rw e rows tab) (hν : z.ν = 15 + e)
variable (g z s₀) in
def Fed (x : Built) (n : ℕ) (y : vole.channel.Sender × alloc.vec.Vec U128 × U128 × alloc.vec.Vec U128 × list.prover.Folded) : Prop :=
  ∃ j, Left z j (below z n) ∧ Sent g z s₀ y.1 j ∧ y.2.1.val.length = z.ν ∧ y.2.2.2.1.val.length = x.1.length ∧ Stored x (wt y.2.2.2.1.val)
include h G hC hs hν
theorem depths_total {V} (ht : Filled t x e V) (ke : alloc.vec.Vec U128) (lk : ke.val.length = keys) (y) (hy : Fed g z s₀ x z.top y) :
    list.prover.prove_loop1 ⟨1#usize, c.layers.len⟩ c.nodes c.layers c.row_bits c.key_bits c.outputs t rw y.1 ke y.2.1 y.2.2.1
      y.2.2.2.1 y.2.2.2.2 ⦃ r => Sent g z s₀ r z.steps.length ⦄ := by
  have := h.layers; have := hs.small; have := h.formed.small
  refine index_loop _ (fun i y => 1 ≤ i ∧ Fed g z s₀ x (z.top - (i - 1)) y) _ _ _ _ (by simp; omega) ⟨le_rfl, hy⟩ ?_ ?_
  swap
  · rintro it it' ⟨r, p, v, w, F⟩ e ⟨_, j, hj, hr, _⟩
    loop_body list.prover.prove_loop1.body e
    refine ⟨_, rfl, ?_⟩
    rw [show z.top - (c.layers.len.val - 1) = 0 by simp; omega] at hj
    exact hj.nil ▸ hr
  rintro i it it' ⟨r, p, v, w, F⟩ hi e' ⟨i1, j, hl, hr, hp, lw, sw⟩
  have hi : i.val ≤ z.top := by simp at hi; omega
  let d : Fin z.top := ⟨z.top - i.val, by omega⟩
  rw [show z.top - (i.val - 1) = d.val + 1 by simp [d]; omega] at hl
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := Left.layer d hl
  loop_body list.prover.prove_loop1.body e'
  simp only [alloc.vec.Vec.deref_mut]
  step as ⟨dp, hd⟩
  have hd : dp.val = d.val + 1 := by simp [d] at hd ⊢; omega
  refine spec_bind (take_layer_spec h G dp (by omega) w.slice lw) fun ⟨gw, w1⟩ ⟨lg, hg, l1, h1⟩ => ?_
  have sw1 : Stored x (wt w1.val) := by rw [show wt w1.val = _ from h1, hd]; exact G.rest sw _
  refine spec_bind (key_part_spec graded_field h _ (by simpa using l1) _ (by simp [lk]) (by simp)) fun kp _ => ?_
  refine spec_bind (blocks_spec hs) fun nb hnb => spec_bind (linear_part_spec h ht nb hnb _ (by simpa using l1) (fun i hi a b => ?_) kp)
    fun lin ⟨ll, hlin⟩ => spec_bind (summand_new_spec h ht dp (by omega) gw lin) fun S ⟨e1, e2, e3, ws, w1', w2, w3, w4⟩ => ?_
  · have := (sw1 (wr i) (by rw [wt_wr (by omega)]; rwa [deref_val] at a)).2
    rw [G.val hi] at this; exact this.resolve_left b
  have lS : S.gate_weights.val.length = (gatesAt x.1 3 dp.val).length := e1 ▸ lg
  have := gatesAt_length x.1 3 dp.val
  have lz : z.lg d = Nat.clog 2 (gatesAt x.1 3 dp.val).length := hd ▸ lg_eq L s G hC d
  let Λ (p : ℕ) := ∑ m ∈ range x.1.length, (if x.1[m]!.kind = 1 then 0 else fv w1.val m * V m (rowOf p)) + fe kp
  have hS : Summed S t x e ws Λ :=
    ⟨w1', w2, w3, e3.trans lS.symm, by omega, fun g hg => ⟨(w4 g (lS ▸ hg)).1.1, (w4 g (lS ▸ hg)).2.1⟩, e2 ▸ ll, hs.small,
      fun b hb i hi => by simp only [e2, hlin b hb i hi, Λ, rowOf_place _ hi, deref_val]; rfl⟩
  have hR := any_rounds hX s1 (s₀ := s₀) (A := tA S (opT V ws) Λ) (B := tB S (opT V ws)) (G := S.gate_weights.val.length + 1)
  refine spec_bind (on_grid_spec hS ht _ (by simp [show p.val.length = _ from hp, hν])) fun gr ⟨lgr, hgr⟩ => ?_
  refine spec_bind (grid_rounds_spec hR (m := 9 + e) (by omega) gr ⟨p, v⟩ r ⟨hp, hr⟩ lgr
    (by simpa only [deref_val] using hgr)) fun ⟨c1, r1⟩ a1 => ?_
  refine spec_bind (fold_chunks_spec hS ht _ (by rw [deref_val, a1.1]; omega) F) fun F1 hF1 => ?_
  refine spec_bind (field_rounds_spec hS.wired hR (m := 9 + e) (by omega) (by omega) c1 r1 a1
    (by simpa only [deref_val] using hF1)) fun ⟨F2, c2, r2⟩ ⟨⟨b1, b3⟩, hF2⟩ => ?_
  refine spec_bind (factors_spec hS.wired hF2) fun ⟨lf, rt⟩ ⟨f1, f2, _⟩ =>
    spec_bind (dot_spec _ _ (by rw [deref_val, deref_val]; omega)) fun pr _ => ?_
  obtain ⟨m, b3, hm⟩ := b3.next _
  refine spec_bind (send_one_spec hX b3 s2 rfl pr (y := 0) hm) fun ⟨_, r3⟩ ⟨_, t3⟩ => ?_
  refine spec_bind (inner_rounds_spec lf rt r3 (f2.trans f1.symm) (f1 ▸ hS.many) (n := z.lg d) (by rw [f1, lS, lz])
    (fun k _ t => Sent g z s₀ t (j + z.ν + 1 + k)) ⟨m, t3⟩ fun k n _ _ a b hn _ t1 _ _ => t1.two hX (s3 ⟨k, by omega⟩) rfl a b)
    fun ⟨⟨gp, a, b⟩, r4⟩ ⟨lp, t4, _⟩ => spec_bind (t4.two hX s4 rfl a b) fun ⟨lam, r5⟩ ⟨m, t5⟩ =>
      spec_bind (sender_challenge_spec hX t5 s5 rfl) fun ⟨mu, r6⟩ ⟨_, t6⟩ => ?_
  step; step; step; step; step
  refine spec_bind (add_operands_spec h G dp (by omega) w1 _ _ lam mu l1 (w := wt w.val) (by simpa using lS)
    (by simpa only [deref_val, e1, slice_val] using hg) lz (by simpa using lp) _ fun _ => rfl) fun w2 ⟨l2, h2⟩ =>
      (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
  rw [show z.top - (i.val + 1 - 1) = d.val by simp [d]]
  exact ⟨_, s6, ⟨m, t6⟩, b1, l2, h2 ▸ sw1.add (.sum _ fun i _ => .smul _ (.add (.smul _ (G.factors ..).1) (.smul _ (G.factors ..).2)))⟩
/-- On any rows the prover returns, and what it sent follows some rule. -/
theorem list_prove_total (ht : Planned t x) (k : Slice U64) (lk : keys ≤ 64 * k.val.length) {V} (hR : Runs keys x.1 tab (num k.val) V)
    (h0 : s₀.sent.val = []) (h1 : s₀.pads.val.length = pads z) (u : ℕ → K) : list.prover.prove c t rw k s₀
      ⦃ t' r => t' = { t with values := t'.values } ∧ ∃ a, Says (z := z) g a (dig s₀.transcript) u (r.sent.val.map fe) ⦄ := by
  have lo : x.2.length = z.outs := by rw [← L.outs s, hC]; exact (List.length_map _).symm
  have lo' : c.outputs.val.length = z.outs := by rw [← lo, ← h.outputs, nats_length]
  have hl : rw.log_len.val = z.ν := hs.log.trans hν.symm
  have := h.keyBits
  unfold list.prover.prove
  simp only [list.rows.Rows.impl.log_len, bind_tc_ok]
  refine spec_bind (trace_evaluate_spec h ht hs k _ h.keyBits lk hR) fun t' ⟨et, ht'⟩ => ?_
  refine spec_bind (key_elements_spec k _ (by omega)) fun ke ⟨l, k1, k2, _⟩ => ?_
  have t0 : Told g z 0 s₀ s₀ 0 := ⟨rfl, h1, by simp [h0, off], rfl, by simp⟩
  refine spec_bind (sender_challenges_spec hX t0 _ fun k hk => ⟨_, by simpa using left_start.1 ⟨k, hl ▸ hk⟩, rfl⟩) fun ⟨p, r1⟩ ⟨lp, _, t1⟩ => ?_
  rw [zero_add, hl] at t1
  step as ⟨z0, hz⟩
  refine spec_bind (sender_challenges_spec hX t1 _ fun k hk => ⟨_, left_start.2.1 ⟨k, by simpa [lo'] using hk⟩, rfl⟩)
    fun ⟨q, r2⟩ ⟨lq, _, t2⟩ => ?_
  simp only [vec_len_val, lo', hl] at lp lq t2 ⊢
  refine spec_bind (on_outputs_spec h _ (by simp [lq, lo])) fun v ⟨lv, hv⟩ => ?_
  have out (i) (hi : i ∈ range x.2.length) : x.2[i]! ∈ x.2 := by simp [mem_range.1 hi]
  refine spec_bind (depths_total hX h G hC hs hν ht' ke (by simp [k1, k2, this]) (r2, p, z0, v, _) ⟨_, left_start.2.2, ⟨_, t2⟩, lp, lv,
    hv ▸ .sum _ fun i hi => G.single ⟨h.outs _ (out i hi), .inl (out i hi)⟩ _⟩) fun r ⟨m, hr⟩ => (spec_ok _).2 ⟨et,
      ((), fun _ l => msgAt z (r.sent.val.map fe) (l.length - 1)), by rw [List.length_map, hr.length, off, List.take_length]; rfl, fun j _ => ?_⟩
  obtain ⟨_, _, e', n⟩ := talk_snd g (z := z) (h := dig s₀.transcript) (m := msgAt z (r.sent.val.map fe)) j
  simp only [List.length_map, e', List.length_cons, n, Nat.add_sub_cancel]
/-- The rule is the model's if the circuit accepts the rows. -/
theorem list_prove_any (ht : Planned t x) (B : ℕ → R → K) (hB : ∀ r, ∀ i < rows, B r (ρ i) = algebraMap F2 K (tab r i))
    (hB' : ∀ p < 2 ^ z.ν, B (rowOf p) = L.table s (vtx _ p)) (k : Slice U64) (lk : keys ≤ 64 * k.val.length) (w : Bits T) {kv}
    (hkv : kv = fun j => L.key j fun i => algebraMap F2 K (Sum.elim 0 w i)) (hk : ∀ i < keys, kv (κ i) = bt (num k.val) i)
    (h0 : s₀.sent.val = []) (h1 : s₀.pads.val.length = pads z) (u : ℕ → K) (hu : ∀ i < pads z, fv s₀.pads.val i = u i) :
    list.prover.prove c t rw k s₀ ⦃ t' r => t' = { t with values := t'.values } ∧ ∃ a, Says g a (dig s₀.transcript) u (r.sent.val.map fe) ∧
      ((∀ i, (L.circuit s).Accepts kv fun j => algebraMap F2 K (L.rows s i j)) → a = L.say s (Sum.elim 0 w)) ⦄ := by
  by_cases acc : ∀ i, (L.circuit s).Accepts kv fun j => algebraMap F2 K (L.rows s i j)
  · exact spec_mono (list_prove_spec hX h G hC ht hs hν B hB hB' k lk w hkv hk acc s₀ h0 h1 u hu) fun _ k => ⟨k.1, _, k.2, fun _ => rfl⟩
  · exact spec_mono (list_prove_total hX h G hC hs hν ht k lk (G.runs B kv hB hk) h0 h1 u) fun _ ⟨k, a, b⟩ => ⟨k, a, b, (absurd · acc)⟩
end VrfRefine.Rotatable
