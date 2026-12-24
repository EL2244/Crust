import VrfRefine.Rotatable.Proof.Builder
import VrfRefine.Rotatable.Proof.F320
import Vrf.Transparency.Proof.BytesBuilds
/-! # The crate's steps on 320 wires are the model's -/
noncomputable section
namespace VrfRefine.Rotatable.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust Vrf.Transparency.Bytes.Gates
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At
variable {rows keys n m : ℕ} {b : list.circuit.Builder} {ns : List Node} {x : Built} {l : List U32}

variable (rows keys) in
/-- The builder holds the nodes of x, and l its m wires. -/
structure Rep (n m : ℕ) (b : list.circuit.Builder) (l : List U32) (x : Built) : Prop where
  (sim : Sim rows keys n b x.1) (wires : nats l = x.2) (len : l.length = m) (lt : ∀ w ∈ x.2, w < x.1.length)
theorem Rep.mono (h : Rep rows keys n m b l x) {k} (e : n ≤ k) : Rep rows keys k m b l x := { h with sim := h.sim.mono e }
theorem Rep.get (h : Rep rows keys n m b l x) {i} (hi : i < m) : l[i]!.val = x.2[i]! ∧ x.2[i]! < x.1.length := by
  have : i < x.2.length := by rw [← h.wires, nats_length, h.len]; exact hi
  exact ⟨by rw [← h.wires, nats_at], h.lt _ (by rw [getElem!_pos x.2 i this]; exact List.getElem_mem _)⟩
theorem Rep.set (h : Rep rows keys n m b l x) {i t w b' k} (g : Made rows keys k x.1 (gate 2 x.2[i]! t x.1) w b') :
    Rep rows keys k m b' (l.set i w) (addAt x i t) :=
  ⟨g.1, by rw [addAt, ← g.2.1, ← h.wires]; simp [nats], by simp [h.len], fun v o => by
    rcases List.mem_or_eq_of_mem_set o with o | rfl
    exacts [(h.lt v o).trans_le g.2.2.2, g.2.2.1]⟩
theorem Rep.push (h : Rep rows keys n m b l x) {w b' k} {y : List Node × ℕ} (g : Sim rows keys k b' y.1) (e : w.val = y.2) (lt : y.2 < y.1.length)
    (le : x.1.length ≤ y.1.length) : Rep rows keys k (m + 1) b' (l ++ [w]) (y.1, x.2 ++ [y.2]) :=
  ⟨g, by simp [← h.wires, ← e, nats], by simp [h.len], fun v o => by
    rcases List.mem_append.1 o with o | o
    exacts [(h.lt v o).trans_le le, List.mem_singleton.1 o ▸ lt]⟩
theorem fold_each {σ α β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (R : ℕ → σ → α → Prop) (step : α → ℕ → α)
    (post : β → Prop) (k : Usize) (s x) (h0 : R 0 s x)
    (hs : ∀ (i : Usize) it it' s x, i.val < k.val → nextOf it = ok (some i, it') → R i.val s x →
      body (it, s) ⦃ r => ∃ s', r = .cont (it', s') ∧ R (i.val + 1) s' (step x i.val) ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → R k.val s ((List.range k.val).foldl step x) →
      body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) : loop body (⟨0#usize, k⟩, s) ⦃ post ⦄ :=
  index_loop body (fun i s => R i s ((List.range i).foldl step x)) post _ k s (by simp) h0
    (fun i it it' s hi e h => by rw [List.range_succ, List.foldl_concat]; exact hs i it it' s _ hi e h) hd

variable {s : Slice U32}
theorem add_spec (h : Rep rows keys n 320 b s.val x) (a : Usize) (t : Slice U32) {k c} (ht : nats t.val = .range' k c)
    (ha : a.val + c ≤ 320) (hk : k + c ≤ rows + keys) (hn : n + c ≤ 2 ^ 18) :
    ascon.circuit.add b s a t ⦃ b' s' => Rep rows keys (n + c) 320 b' s'.val (Bytes.add x a.val (.range' k c)) ⦄ := by
  have tl : t.val.length = c := by simpa using congrArg List.length ht
  unfold ascon.circuit.add ascon.circuit.add_loop
  refine fold_each _ (fun i (p : _ × Slice U32) y => Rep rows keys (n + i) 320 p.1 p.2.val y)
    (fun x i => addAt x (a.val + i) (List.range' k c)[i]!) _ _ _ x h ?_ ?_
  · rintro i it it' ⟨b, s⟩ x hi e h
    dsimp only at h
    have hi : i.val < c := by simpa [tl] using hi
    have := h.len; have := h.sim.wf.long; have := usize_big
    loop_body ascon.circuit.add_loop.body e
    step as ⟨j, hj⟩; step as ⟨u, hu⟩; step as ⟨v, hv⟩
    have g := h.get (i := j.val) (by omega)
    have : v.val = (List.range' k c)[i.val]! := by rw [← ht, nats_at, hv]
    refine spec_bind (xor_spec h.sim (by omega) u v (by rw [hu]; omega) (by simp [this, hi]; omega)) fun ⟨w, b'⟩ d => ?_
    step as ⟨j', hj'⟩; step as ⟨s', hs⟩
    refine ⟨_, rfl, ?_⟩
    rw [hs, hj', ← hj, ← this]
    exact h.set (by rwa [← g.1, ← hu])
  · rintro it it' ⟨b, s⟩ e h
    loop_body ascon.circuit.add_loop.body e
    exact ⟨_, rfl, by simpa [Bytes.add, tl] using h⟩
theorem add_constant_spec (h : Rep rows keys n 320 b s.val x) (c : Array U64 5#usize) (hn : n + 320 ≤ 2 ^ 18) :
    ascon.circuit.add_constant b s c ⦃ b' s' => Rep rows keys (n + 320) 320 b' s'.val (addConst (rows + keys) x (num c.val)) ⦄ := by
  unfold ascon.circuit.add_constant ascon.circuit.add_constant_loop
  simp only [global_simps]
  refine fold_each _ (fun i (p : _ × Slice U32) y => Rep rows keys (n + i) 320 p.1 p.2.val y)
    (fun x i => if (num c.val).testBit i then addAt x i (rows + keys) else x) _ _ _ x h ?_ ?_
  · rintro i it it' ⟨b, s⟩ x hi e h
    dsimp only at h
    have hi : i.val < 320 := hi
    have := h.len
    loop_body ascon.circuit.add_constant_loop.body e
    step as ⟨u, hu⟩; step as ⟨v, hv⟩
    simp only [← testBit_iff, Bool.decide_eq_true] at hv
    rw [← hv]
    split
    · step as ⟨u, hu⟩
      have g := h.get hi
      refine spec_bind (not_spec h.sim (by omega) u (by rw [hu]; omega)) fun ⟨w, b'⟩ d => ?_
      step as ⟨s', hs⟩
      refine ⟨_, rfl, ?_⟩
      rw [hs]
      exact h.set (by rwa [← g.1, ← hu])
    · exact (spec_ok _).2 ⟨_, rfl, h.mono (by omega)⟩
  · rintro it it' ⟨b, s⟩ e h
    loop_body ascon.circuit.add_constant_loop.body e
    exact ⟨_, rfl, h⟩
theorem mix_spec (h : Rep rows keys n 320 b s.val x) (t u : Usize) (ht : t.val < 5) (hu : u.val < 5) (hn : n + 64 ≤ 2 ^ 18) :
    ascon.circuit.mix b s t u ⦃ b' s' => Rep rows keys (n + 64) 320 b' s'.val (mix x t.val u.val) ⦄ := by
  unfold ascon.circuit.mix ascon.circuit.mix_loop
  refine fold_each _ (fun i (p : _ × Slice U32) y => Rep rows keys (n + i) 320 p.1 p.2.val y)
    (fun x i => addAt x (64 * t.val + i) x.2[64 * u.val + i]!) _ _ _ x h ?_ ?_
  · rintro i it it' ⟨b, s⟩ x hi e h
    dsimp only at h
    have hi : i.val < 64 := hi
    have := h.len; have := usize_big
    loop_body ascon.circuit.mix_loop.body e
    step as ⟨j, hj⟩; step as ⟨j1, hj1⟩; step as ⟨p, hp⟩; step as ⟨k, hk⟩; step as ⟨k1, hk1⟩; step as ⟨q, hq⟩
    have g := h.get (i := j1.val) (by omega)
    have g' := h.get (i := k1.val) (by omega)
    refine spec_bind (xor_spec h.sim (by omega) p q (by rw [hp]; omega) (by rw [hq]; omega)) fun ⟨w, b'⟩ d => ?_
    step as ⟨o, ho⟩; step as ⟨o1, ho1⟩; step as ⟨s', hs⟩
    refine ⟨_, rfl, ?_⟩
    rw [hs, ho1, ho, ← hj, ← hj1, ← hk, ← hk1]
    exact h.set (by rwa [← g.1, ← g'.1, ← hp, ← hq])
  · rintro it it' ⟨b, s⟩ e h
    loop_body ascon.circuit.mix_loop.body e
    exact ⟨_, rfl, h⟩
theorem turns_eq : ∀ i : Fin 5, (vrf_primitives.ascon.ROTATIONS.val[i.val]!.val[0]!).val = (Vrf.Ascon.turns (.ofNat 5 i)).1.val ∧
    (vrf_primitives.ascon.ROTATIONS.val[i.val]!.val[1]!).val = (Vrf.Ascon.turns (.ofNat 5 i)).2.val := by
  unfold vrf_primitives.ascon.ROTATIONS; decide +kernel
theorem linear_spec (h : Rep rows keys n 320 b s.val x) (hn : n + 640 ≤ 2 ^ 18) :
    ascon.circuit.linear b s ⦃ o b' => Rep rows keys (n + 640) 320 b' o.val (linear x) ⦄ := by
  unfold ascon.circuit.linear ascon.circuit.linear_loop
  simp only [global_simps]
  refine fold_each _ (fun i (p : _ × alloc.vec.Vec U32) y => Rep rows keys (n + 2 * i) i p.1 p.2.val y ∧ x.1.length ≤ y.1.length)
    (fun y i => let t := Vrf.Ascon.turns (.ofNat 5 (i / 64))
      let u := gate 2 x.2[i]! x.2[64 * (i / 64) + (i % 64 + t.1.val) % 64]! y.1
      let v := gate 2 u.2 x.2[64 * (i / 64) + (i % 64 + t.2.val) % 64]! u.1
      (v.1, y.2 ++ [v.2])) _ _ _ (x.1, []) ⟨⟨h.sim, rfl, rfl, nofun⟩, le_rfl⟩ ?_ ?_
  · rintro i it it' ⟨b, o⟩ y hi e ⟨r, le⟩
    dsimp only at r
    have hi : i.val < 320 := hi
    have := h.len; have := r.len; have := usize_big
    obtain ⟨t1, t2⟩ := turns_eq ⟨i.val / 64, by omega⟩
    have := (Vrf.Ascon.turns (.ofNat 5 (i.val / 64))).1.val_lt; have := (Vrf.Ascon.turns (.ofNat 5 (i.val / 64))).2.val_lt
    simp only [ascon.circuit.linear_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩; step as ⟨c, hc⟩; step as ⟨i1, e1⟩; step as ⟨r1, f1⟩; step as ⟨i2, e2⟩
    have c2 : (UScalar.cast .Usize i2).val = (Vrf.Ascon.turns (.ofNat 5 (i.val / 64))).1.val := by rw [cast_wire, e2, f1, ha]; exact t1
    step as ⟨i4, e4⟩; step as ⟨i5, e5⟩; step as ⟨i6, e6⟩; step as ⟨p, hp⟩
    step as ⟨i7, e7⟩; step as ⟨r2, f2⟩; step as ⟨i8, e8⟩
    have c8 : (UScalar.cast .Usize i8).val = (Vrf.Ascon.turns (.ofNat 5 (i.val / 64))).2.val := by rw [cast_wire, e8, f2, ha]; exact t2
    step as ⟨i10, e10⟩; step as ⟨i11, e11⟩; step as ⟨i12, e12⟩; step as ⟨q, hq⟩; step as ⟨z, hz⟩
    have g := h.get hi
    have g1 := h.get (i := i6.val) (by omega)
    have g2 := h.get (i := i12.val) (by omega)
    rw [← hz] at g; rw [← hp] at g1; rw [← hq] at g2
    refine spec_bind (xor_spec r.sim (by omega) z p (by omega) (by omega)) fun ⟨w, b1⟩ ⟨d1, d2, d3, d4⟩ => ?_
    refine spec_bind (xor_spec d1 (by omega) w q (by omega) (by omega)) fun ⟨w', b2⟩ ⟨k1, k2, k3, k4⟩ => ?_
    step as ⟨o', ho⟩
    refine ⟨_, rfl, ?_⟩
    dsimp only
    rw [← c2, ← c8, ho, show 64 * (i.val / 64) + (i.val % 64 + (UScalar.cast .Usize i2).val) % 64 = i6.val by omega,
      show 64 * (i.val / 64) + (i.val % 64 + (UScalar.cast .Usize i8).val) % 64 = i12.val by omega, ← g.1, ← g1.1, ← g2.1, ← d2]
    exact ⟨(r.push k1 k2 k3 (by omega)).mono (by omega), by omega⟩
  · rintro it it' ⟨b, s⟩ e h
    loop_body ascon.circuit.linear_loop.body e
    exact ⟨_, rfl, h.1⟩
theorem layer_spec (h : Rep rows keys n 320 b s.val x) (hn : n + 960 ≤ 2 ^ 18) (o : alloc.vec.Vec U32) (ho : o.val = []) :
    ascon.circuit.sbox_loop ⟨0#usize, 320#usize⟩ b s o ⦃ b' o => Rep rows keys (n + 960) 320 b' o.val (andLayer x) ⦄ := by
  unfold ascon.circuit.sbox_loop
  refine fold_each _ (fun i (p : _ × alloc.vec.Vec U32) y => Rep rows keys (n + 3 * i) i p.1 p.2.val y ∧ x.1.length ≤ y.1.length)
    (fun y i => let u := gate 3 x.2[(i + 64) % 320]! x.2[(i + 128) % 320]! y.1
      let v := gate 2 u.2 x.2[(i + 128) % 320]! u.1
      let w := gate 2 v.2 x.2[i]! v.1
      (w.1, y.2 ++ [w.2])) _ _ _ (x.1, []) ⟨⟨h.sim, by simp [ho, nats], by simp [ho], nofun⟩, le_rfl⟩ ?_ ?_
  · rintro i it it' ⟨b, o⟩ y hi e ⟨r, le⟩
    dsimp only at r
    have hi : i.val < 320 := hi
    have := h.len; have := r.len; have := usize_big
    loop_body ascon.circuit.sbox_loop.body e
    step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨p, hp⟩; step as ⟨i3, e3⟩; step as ⟨i4, e4⟩; step as ⟨q, hq⟩
    have g := h.get hi
    have g1 := h.get (i := i2.val) (by omega)
    have g2 := h.get (i := i4.val) (by omega)
    rw [← hp] at g1; rw [← hq] at g2
    refine spec_bind (and_spec r.sim (by omega) p q (by omega) (by omega)) fun ⟨w, b1⟩ ⟨d1, d2, d3, d4⟩ => ?_
    refine spec_bind (xor_spec d1 (by omega) w q (by omega) (by omega)) fun ⟨w', b2⟩ ⟨k1, k2, k3, k4⟩ => ?_
    step as ⟨z, hz⟩
    rw [← hz] at g
    refine spec_bind (xor_spec k1 (by omega) w' z (by omega) (by omega)) fun ⟨w'', b3⟩ ⟨m1, m2, m3, m4⟩ => ?_
    step as ⟨o', ho⟩
    refine ⟨_, rfl, ?_⟩
    simp only [← e1, ← e2, ← e3, ← e4, ← g.1, ← g1.1, ← g2.1, ← d2, ← k2, ho]
    exact ⟨(r.push m1 m2 m3 (by omega)).mono (by omega), by omega⟩
  · rintro it it' ⟨b, s⟩ e h
    loop_body ascon.circuit.sbox_loop.body e
    exact ⟨_, rfl, h.1⟩
end VrfRefine.Rotatable.Build
