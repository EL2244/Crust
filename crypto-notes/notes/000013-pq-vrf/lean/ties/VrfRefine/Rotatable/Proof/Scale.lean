import VrfRefine.Rotatable.Proof.Gates
/-! # The crate's product by a constant is the model's -/
noncomputable section
namespace VrfRefine.Rotatable.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust Vrf.Transparency.Bytes.Gates
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At
variable {rows keys n : ℕ} {b : list.circuit.Builder} {ns : List Node} {x : Built} {s : Slice U32}

variable (rows keys) in
/-- The builder holds the nodes of z, at least m, and o is its sum. -/
structure Part (n m : ℕ) (b : list.circuit.Builder) (o : Option U32) (z : List Node × Option ℕ) : Prop where
  (sim : Sim rows keys n b z.1) (wire : o.map (·.val) = z.2) (lt : ∀ w, z.2 = some w → w < z.1.length) (le : m ≤ z.1.length)
theorem add_to_spec {m o z} (h : Part rows keys n m b o z) (hn : n < 2 ^ 18) (t : U32) (ht : t.val < z.1.length) :
    list.circuit.Builder.add_to b o t ⦃ w b' => Part rows keys (n + 1) m b' (some w) (addTo z t.val) ⦄ := by
  obtain ⟨ns, z⟩ := z
  obtain ⟨h, rfl, lt, le⟩ := h
  cases o with
  | none => exact (spec_ok _).2 ⟨h.mono (by omega), rfl, fun w e => Option.some.inj e ▸ ht, le⟩
  | some u => exact spec_mono (xor_spec h hn u t (lt _ rfl) ht) fun ⟨w, b'⟩ ⟨d1, d2, d3, d4⟩ =>
      ⟨d1, congrArg some d2, fun w e => Option.some.inj e ▸ d3, le.trans d4⟩
theorem four_spec {b₀ n₀} (h₀ : Rep rows keys n₀ 320 b₀ s.val x) (h : Sim rows keys n b ns) (le : x.1.length ≤ ns.length)
    (hn : n + 4 ≤ 2 ^ 18) (cols : Slice (Array U64 5#usize)) (row a : Usize) (hr : row.val < 320) {g} (hg : g < 80) (ha : a.val = 4 * g)
    {p : ℕ → Bool} (hl : cols.val.length = 320) (hp : ∀ i < 320, (num cols.val[i]!.val).testBit row.val = p i) :
    ascon.circuit.sum_of_four b s cols row a ⦃ o b' => Part rows keys (n + 4) ns.length b' o (four p x.2 ns g) ⦄ := by
  have := usize_big; have := h₀.len
  unfold ascon.circuit.sum_of_four ascon.circuit.sum_of_four_loop
  step as ⟨c, hc⟩
  refine index_loop _ (fun k (q : _ × Option U32) => a.val ≤ k ∧ Part rows keys (n + (k - a.val)) ns.length q.1 q.2
    ((List.range' a.val (k - a.val)).foldl (fun part i => if p i then addTo part x.2[i]! else part) (ns, none))) _ _ _ _ (by omega)
    ⟨le_rfl, by simpa using ⟨h, rfl, nofun, le_rfl⟩⟩ ?_ ?_
  · rintro i it it' ⟨b, o⟩ hi e ⟨l, r⟩
    rw [show i.val + 1 - a.val = i.val - a.val + 1 by omega, List.range'_concat, List.foldl_concat,
      show a.val + 1 * (i.val - a.val) = i.val by omega]
    generalize List.foldl _ _ _ = z at *
    dsimp only at r
    loop_body ascon.circuit.sum_of_four_loop.body e
    step as ⟨y, hy⟩; step as ⟨u, hu⟩; step as ⟨v, hv⟩
    simp only [← testBit_iff, Bool.decide_eq_true, hy, hp i.val (by omega)] at hv
    rw [← hv]
    split
    · step as ⟨t, ht⟩
      have g := h₀.get (i := i.val) (by omega)
      rw [← ht] at g
      refine spec_bind (add_to_spec r (by omega) t (by have := r.le; omega)) fun ⟨w, b'⟩ d => ?_
      exact (spec_ok _).2 ⟨_, rfl, by omega, g.1 ▸ d⟩
    · exact (spec_ok _).2 ⟨_, rfl, by omega, { r with sim := r.sim.mono (by omega) }⟩
  · rintro it it' ⟨b, o⟩ e ⟨l, r⟩
    loop_body ascon.circuit.sum_of_four_loop.body e
    rw [hc, Nat.add_sub_cancel_left, ha] at r
    exact ⟨_, rfl, r⟩
theorem total_spec {b₀ n₀} (h₀ : Rep rows keys n₀ 320 b₀ s.val x) (h : Sim rows keys n b ns) (le : x.1.length ≤ ns.length)
    (hn : n + 400 ≤ 2 ^ 18) (cols : alloc.vec.Vec (Array U64 5#usize)) (row k : Usize) (hr : row.val < 320) (hk : k.val = 80)
    {p : ℕ → Bool} (hl : cols.val.length = 320) (hp : ∀ i < 320, (num cols.val[i]!.val).testBit row.val = p i) :
    ascon.circuit.scale_loop1_loop0 ⟨0#usize, k⟩ b s cols row none
      ⦃ b' o => Part rows keys (n + 400) ns.length b' o (total p x.2 ns) ⦄ := by
  have := usize_big
  unfold ascon.circuit.scale_loop1_loop0
  refine fold_each _ (fun i (q : _ × Option U32) z => Part rows keys (n + 5 * i) ns.length q.1 q.2 z)
    (fun total g => join (four p x.2 total.1 g) total.2) _ _ _ (ns, none) ⟨h, rfl, nofun, le_rfl⟩ ?_ ?_
  · rintro i it it' ⟨b, o⟩ z hi e r
    dsimp only at r
    have := r.le
    loop_body ascon.circuit.scale_loop1_loop0.body e
    step as ⟨a, ha⟩
    refine spec_bind (four_spec h₀ r.sim (by omega) (by omega) cols.deref row a hr (hk ▸ hi) ha (by rwa [deref_val]) (p := p) (by rwa [deref_val])) fun ⟨u, b'⟩ d => ?_
    simp only [uncurry'_pair] at d
    generalize four _ _ _ _ = q at *
    obtain ⟨q, q'⟩ := q
    obtain ⟨d, rfl, lt, le⟩ := d
    have r' : Part rows keys (n + 5 * i.val + 4) ns.length b' o (q, z.2) :=
      ⟨d, r.wire, fun w e => (r.lt w e).trans_le le, r.le.trans le⟩
    cases u with
    | none => exact (spec_ok _).2 ⟨_, rfl, { r' with sim := d.mono (by omega) }⟩
    | some u => exact spec_bind (add_to_spec r' (by omega) u (lt _ rfl)) fun ⟨w, b'⟩ d => (spec_ok _).2 ⟨_, rfl, d⟩
  · rintro it it' ⟨b, o⟩ e r
    loop_body ascon.circuit.scale_loop1_loop0.body e
    rw [hk] at r
    exact ⟨_, rfl, r⟩
theorem columns_spec (f : Array U64 5#usize) (v : alloc.vec.Vec _) (hv : v.val = []) (k : Usize) (hk : k.val = 320) :
    ascon.circuit.scale_loop0 ⟨0#usize, k⟩ v f
      ⦃ c => c.val.length = 320 ∧ ∀ i < 320, e320 c.val[i]! = e320 f * AdjoinRoot.root f320 ^ i ⦄ := by
  have := usize_big
  unfold ascon.circuit.scale_loop0
  refine index_loop _ (fun k (q : alloc.vec.Vec _ × _) => q.1.val.length = k ∧ e320 q.2 = e320 f * AdjoinRoot.root f320 ^ k ∧
    ∀ i < k, e320 q.1.val[i]! = e320 f * AdjoinRoot.root f320 ^ i) _ _ _ _ (by simp) ⟨by simp [hv], by simp, nofun⟩ ?_ ?_
  · rintro i it it' ⟨c, a⟩ hi e ⟨r1, r2, r3⟩
    dsimp only at r1 r2 r3
    loop_body ascon.circuit.scale_loop0.body e
    step as ⟨c', hc⟩; step as ⟨a', ha⟩
    refine ⟨_, rfl, by simp [hc, r1], by rw [ha, r2, e320_two, pow_succ, mul_assoc], fun j l => ?_⟩
    rw [hc, push_at _ _ _ (by omega)]
    split
    · rw [r2, ← r1, ‹j = _›]
    · exact r3 j (by omega)
  · rintro it it' ⟨c, a⟩ e ⟨r1, -, r3⟩
    loop_body ascon.circuit.scale_loop0.body e
    exact ⟨_, rfl, hk ▸ r1, hk ▸ r3⟩
theorem rows_spec (h : Rep rows keys n 320 b s.val x) (hn : n + 128000 ≤ 2 ^ 18) (c : alloc.vec.Vec (Array U64 5#usize))
    (p : ℕ → ℕ → Bool) (c1 : c.val.length = 320) (c2 : ∀ row, ∀ i < 320, (num c.val[i]!.val).testBit row = p row i)
    (ne : ∀ row < 320, ∀ ns, (total (p row) x.2 ns).2 ≠ none) (o : alloc.vec.Vec U32) (ho : o.val = []) (k : Usize) (hk : k.val = 320) :
    ascon.circuit.scale_loop1 ⟨0#usize, k⟩ b s c o ⦃ o b' => Rep rows keys (n + 128000) 320 b' o.val ((List.range 320).foldl
      (init := (x.1, [])) fun y row => ((total (p row) x.2 y.1).1, y.2 ++ [(total (p row) x.2 y.1).2.getD 0])) ⦄ := by
  have := usize_big
  unfold ascon.circuit.scale_loop1
  refine fold_each _ (fun i (p : _ × alloc.vec.Vec U32) y => Rep rows keys (n + 400 * i) i p.1 p.2.val y ∧ x.1.length ≤ y.1.length)
    (fun y row => ((total (p row) x.2 y.1).1, y.2 ++ [(total (p row) x.2 y.1).2.getD 0])) _ _ _ (x.1, [])
    ⟨⟨h.sim, by simp [ho, nats], by simp [ho], nofun⟩, le_rfl⟩ ?_ ?_
  · rintro i it it' ⟨b, o⟩ y hi e ⟨r, le⟩
    dsimp only at r
    have := r.len
    loop_body ascon.circuit.scale_loop1.body e
    step as ⟨k, hk⟩
    refine spec_bind (total_spec h r.sim le (by omega) c i k (by omega) hk c1 (c2 _)) fun ⟨b', t⟩ d => ?_
    simp only [uncurry'_pair] at d
    have ne := ne i (by omega) y.1
    generalize total _ _ _ = q at *
    obtain ⟨q, q'⟩ := q
    obtain ⟨d, rfl, lt, le'⟩ := d
    obtain _ | t := t
    · exact absurd rfl ne
    step as ⟨u, hu⟩
    obtain rfl := Option.some.inj hu
    step as ⟨o', ho⟩
    exact ⟨_, rfl, ho ▸ (r.push (y := (q, t.val)) d rfl (lt _ rfl) le').mono (by omega), le.trans le'⟩
  · rintro it it' ⟨b, s⟩ e h
    loop_body ascon.circuit.scale_loop1.body e
    rw [hk] at h
    exact ⟨_, rfl, h.1.mono (by simp)⟩
theorem scale_spec (h : Rep rows keys n 320 b s.val x) (hn : n + 128000 ≤ 2 ^ 18) (f : Array U64 5#usize) (γ : F320ˣ) (hf : e320 f = γ) :
    ascon.circuit.scale b s f ⦃ o b' => Rep rows keys (n + 128000) 320 b' o.val (scale x γ) ⦄ := by
  unfold ascon.circuit.scale
  rw [scale_eq]
  exact spec_bind (columns_spec f _ rfl _ (by simp [global_simps])) fun c ⟨c1, c2⟩ => rows_spec h hn c (picks γ) c1
    (fun row j l => by rw [picks, ← hf, ← c2 j l, num320_e320]) (fun _ l _ => total_ne γ l) _ rfl _ (by simp [global_simps])
end VrfRefine.Rotatable.Build
