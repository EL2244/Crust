import VrfRefine.Rotatable.Proof.List.Base
import VrfRefine.Rotatable.Proof.Loops
import Vrf.Transparency.Proof.BytesGate
/-! # The crate's builder makes the model's gates -/
noncomputable section
namespace VrfRefine.Rotatable.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust Vrf.Transparency.Bytes.Gates
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At
variable {rows keys n : ℕ} {b : list.circuit.Builder} {ns : List Node}

instance someNode : Inhabited list.circuit.Node := ⟨⟨default, default, default, default⟩⟩
instance someLayer : Inhabited list.circuit.Layer := ⟨⟨default, default⟩⟩
/-- The gates whose higher operand is r. -/
def usersOf (ns : List Node) (r : ℕ) : List ℕ := (List.range ns.length).filter fun i => 2 ≤ ns[i]!.kind ∧ ns[i]!.right = r
variable (rows keys) in
/-- The builder b holds the list ns of at most n nodes. -/
structure Sim (n : ℕ) (b : list.circuit.Builder) (ns : List Node) : Prop where
  (nodes : b.nodes.val.map nodeOf = ns) (wf : Wf rows keys ns) (len : ns.length ≤ n)
  (rowBits : b.row_bits.val = rows) (keyBits : b.key_bits.val = keys) (count : b.users.val.length = ns.length)
  users : ∀ r < ns.length, nats b.users.val[r]!.val = usersOf ns r
theorem Sim.mono (h : Sim rows keys n b ns) {m} (l : n ≤ m) : Sim rows keys m b ns := { h with len := h.len.trans l }
theorem node_at {l : List list.circuit.Node} (h : l.map nodeOf = ns) {i} (hi : i < ns.length) : ns[i]! = nodeOf l[i]! := by
  subst h; exact map_at _ (by simpa using hi)
theorem nats_at {ty} (l : List (UScalar ty)) (i : ℕ) : (nats l)[i]! = l[i]!.val := by
  rw [← nats_getD]; simp [List.getElem!_eq_getElem?_getD]
theorem cast_wire (x : U32) : (UScalar.cast .Usize x).val = x.val := by scalar_tac
theorem cast_index (x : Usize) (h : x.val ≤ 2 ^ 18) : (UScalar.cast .U32 x).val = x.val := by scalar_tac
theorem findIdx_range (p : Node → Bool) : ns.findIdx? p = (List.range ns.length).find? fun i => p ns[i]! := by
  refine Option.ext fun i => ?_
  rw [List.findIdx?_eq_some_iff_getElem, List.find?_range_eq_some]
  refine ⟨fun ⟨h, a, b⟩ => ⟨by simpa [h] using a, by simpa, fun j l => by simpa [l.trans h] using b j l⟩, fun ⟨a, h, b⟩ => ?_⟩
  have h : i < ns.length := by simpa using h
  exact ⟨h, by simpa [h] using a, fun j l => by simpa [l.trans h] using b j l⟩
theorem find_spec (h : Sim rows keys n b ns) (k l r : U32) (hk : 2 ≤ k.val) (hr : r.val < ns.length) :
    list.circuit.Builder.find b k l r ⦃ o => o.map (·.val) = ns.findIdx? fun n => n.kind = k.val ∧ n.left = l.val ∧ n.right = r.val ⦄ := by
  have e : ns.findIdx? (fun n => n.kind = k.val ∧ n.left = l.val ∧ n.right = r.val) =
      (usersOf ns r.val).find? fun i => ns[i]!.kind = k.val ∧ ns[i]!.left = l.val := by
    rw [findIdx_range, usersOf, List.find?_filter]
    congr 1; ext i; rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega
  have m : ∀ i ∈ usersOf ns r.val, i < ns.length := fun i m => List.mem_range.1 (List.mem_filter.1 m).1
  have := h.count
  unfold list.circuit.Builder.find
  simp only [lift, bind_tc_ok]
  step as ⟨u, hu⟩
  rw [cast_wire] at hu
  rw [e]
  rw [← h.users _ hr, ← hu] at m ⊢
  refine span_scan stepsSize _ (fun j => ∀ i < j, ¬ (ns[u.val[i]!.val]!.kind = k.val ∧ ns[u.val[i]!.val]!.left = l.val)) _ _ _
    nofun ?_ ?_
  · intro i it it' _ hi e ih
    have hi : i.val < u.val.length := by simpa using hi
    loop_body list.circuit.Builder.find_loop.body e
    step as ⟨w, hw⟩
    have lt : w.val < ns.length := m _ (List.mem_map_of_mem (by rw [hw, getElem!_pos u.val _ hi]; exact List.getElem_mem _))
    step as ⟨x, hx⟩
    · rw [cast_wire]; simpa [← h.nodes] using lt
    rw [cast_wire] at hx
    have v : ns[u.val[i.val]!.val]! = nodeOf x := by rw [← hw, node_at h.nodes lt, hx]
    have no (c : ¬ (x.kind = k ∧ x.left = l)) (j) (hj : j < i.val + 1) :
        ¬ (ns[u.val[j]!.val]!.kind = k.val ∧ ns[u.val[j]!.val]!.left = l.val) := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with o | rfl
      · exact ih j o
      · rw [v]; exact fun d => c ⟨UScalar.eq_of_val_eq d.1, UScalar.eq_of_val_eq d.2⟩
    split
    · split
      · step as ⟨w', hw'⟩
        refine .inr ⟨_, rfl, (List.find?_eq_some_iff_getElem.2 ⟨?_, i.val, by simpa, by simp [nats, hw', hi], fun j o => ?_⟩).symm⟩
        · rw [hw', v]; exact decide_eq_true ⟨congrArg UScalar.val ‹x.kind = k›, congrArg UScalar.val ‹x.left = l›⟩
        · simpa [nats, o.trans hi, imp_iff_not_or] using ih j o
      · exact (spec_ok _).2 <| .inl ⟨rfl, no fun c => absurd c.2 ‹_›⟩
    · exact (spec_ok _).2 <| .inl ⟨rfl, no fun c => absurd c.1 ‹_›⟩
  · intro it it' e ih
    loop_body list.circuit.Builder.find_loop.body e
    refine ⟨_, rfl, (List.find?_eq_none.2 fun x m => ?_).symm⟩
    obtain ⟨j, o, rfl⟩ := List.getElem_of_mem m
    have o' : j < u.val.length := by simpa using o
    simpa [nats, o'] using ih j (by simpa using o')
theorem usersOf_push (x : Node) (r : ℕ) :
    usersOf (ns ++ [x]) r = usersOf ns r ++ if 2 ≤ x.kind ∧ x.right = r then [ns.length] else [] := by
  rw [usersOf, List.length_append, List.length_singleton, List.range_succ, List.filter_append, usersOf]
  congr 1
  · exact List.filter_congr fun i m => by rw [get_prefix (List.prefix_append ..) (List.mem_range.1 m)]
  · simp [List.filter_cons]
theorem usersOf_top (h : Wf rows keys ns) : usersOf ns ns.length = [] := List.filter_eq_nil_iff.2 fun i m => by
  simp only [decide_eq_true_eq]
  intro c
  have := (h.gates i (h.of_kind c.1) (List.mem_range.1 m)).2.2.1
  have := List.mem_range.1 m
  omega
/-- The builder holds y.1, which extends ns, and w is the wire y.2. -/
def Made (rows keys n : ℕ) (ns : List Node) (y : List Node × ℕ) (w : U32) (b : list.circuit.Builder) : Prop :=
  Sim rows keys n b y.1 ∧ w.val = y.2 ∧ y.2 < y.1.length ∧ ns.length ≤ y.1.length
theorem gate_spec (h : Sim rows keys n b ns) (hn : n < 2 ^ 18) (k x y : U32) (hk : k.val = 2 ∨ k.val = 3) (hx : x.val < ns.length)
    (hy : y.val < ns.length) : list.circuit.Builder.gate b k x y ⦃ w b' => Made rows keys (n + 1) ns (gate k.val x.val y.val ns) w b' ⦄ := by
  obtain ⟨w, p, l, lt, -⟩ := h.wf.gate hk hx hy
  have := h.len; have := h.count; have := usize_big
  have : 2 ≤ k.val ∧ k.val ≤ 3 := by omega
  have nl : b.nodes.val.length = ns.length := by simp [← h.nodes]
  unfold list.circuit.Builder.gate
  have o : (if x < y then ok (x, y) else ok (y, x) : Result (U32 × U32)) ⦃ l r => l.val = min x.val y.val ∧ r.val = max x.val y.val ⦄ := by
    split <;> simp only [spec_ok, uncurry'_pair] <;> scalar_tac
  step with o as ⟨lo, hi, e1, e2⟩
  refine spec_bind (find_spec h k lo hi (by omega) (by omega)) fun o ho => ?_
  rw [e1, e2] at ho
  unfold gate at w l lt p ⊢
  rw [← ho] at w l lt p ⊢
  cases o with
  | some o => exact ⟨h.mono (by omega), rfl, lt, le_rfl⟩
  | none =>
    simp only [lift, bind_tc_ok, global_simps, Option.map_none] at w l lt p ⊢
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    rw [cast_wire] at hu hv
    have d1 : ns[x.val]!.depth = u.depth.val := by rw [node_at h.nodes hx, hu]; rfl
    have d2 : ns[y.val]!.depth = v.depth.val := by rw [node_at h.nodes hy, hv]; rfl
    have := h.wf.depth_le hx; have := h.wf.depth_le hy
    have o : (if u.depth < v.depth then ok v.depth else ok u.depth : Result U32) ⦃ d => d.val = max u.depth.val v.depth.val ⦄ := by
      split <;> simp only [spec_ok] <;> scalar_tac
    step with o as ⟨d, hd⟩
    step as ⟨i, hi'⟩
    step as ⟨j, hj⟩
    · scalar_tac
    step as ⟨a, ha⟩
    step as ⟨c, hc⟩
    step as ⟨f, back, hf, hb⟩
    · rw [cast_wire, hc]; simp; omega
    rw [cast_wire, hc, push_at _ _ _ (by omega), if_neg (by omega)] at hf
    have fl : f.val.length ≤ ns.length := by
      rw [← nats_length, hf, h.users _ (by omega)]; exact (List.length_filter_le ..).trans (by simp)
    step as ⟨g, hg⟩
    have cw : (UScalar.cast .U32 b.nodes.len).val = ns.length := by rw [cast_index _ (by simp; omega)]; simpa
    refine ⟨⟨by rw [d1, d2]; simp [ha, h.nodes, nodeOf, e1, e2, hj, hd, hi'], w, by simp; omega, h.rowBits, h.keyBits,
      by simp [hb, hc, h.count], fun r hr => ?_⟩, cw, lt, p.length_le⟩
    simp only [List.length_append, List.length_singleton] at hr
    rw [hb, cast_wire, set_at (by rw [hc]; simp; omega), usersOf_push, ← e2]
    split
    · next c => rw [hg, nats_append, hf, h.users _ (by omega), c, if_pos ⟨by show 2 ≤ k.val; omega, rfl⟩]; simp [nats, cw]
    · next c =>
      rw [if_neg fun d => c d.2.symm, hc, push_at _ _ _ (by omega), List.append_nil]
      split
      · rw [show r = ns.length by omega, usersOf_top h.wf]; rfl
      · exact h.users _ (by omega)
@[step] theorem xor_spec (h : Sim rows keys n b ns) (hn : n < 2 ^ 18) (x y : U32) (hx : x.val < ns.length) (hy : y.val < ns.length) :
    list.circuit.Builder.xor b x y ⦃ w b' => Made rows keys (n + 1) ns (gate 2 x.val y.val ns) w b' ⦄ := by
  simp only [list.circuit.Builder.xor, global_simps]
  exact gate_spec h hn 2#u32 x y (.inl rfl) hx hy
@[step] theorem and_spec (h : Sim rows keys n b ns) (hn : n < 2 ^ 18) (x y : U32) (hx : x.val < ns.length) (hy : y.val < ns.length) :
    list.circuit.Builder.and b x y ⦃ w b' => Made rows keys (n + 1) ns (gate 3 x.val y.val ns) w b' ⦄ := by
  simp only [list.circuit.Builder.and, global_simps]
  exact gate_spec h hn 3#u32 x y (.inr rfl) hx hy
@[step] theorem not_spec (h : Sim rows keys n b ns) (hn : n < 2 ^ 18) (x : U32) (hx : x.val < ns.length) :
    list.circuit.Builder.not b x ⦃ w b' => Made rows keys (n + 1) ns (gate 2 x.val (rows + keys) ns) w b' ⦄ := by
  have := h.wf.long; have := h.len; have := h.rowBits; have := h.keyBits; have := usize_big
  unfold list.circuit.Builder.not
  step as ⟨i, hi⟩
  have c : (UScalar.cast .U32 i).val = rows + keys := by rw [cast_index _ (by omega)]; omega
  simp only [lift, bind_tc_ok, global_simps, ← c]
  exact gate_spec h hn 2#u32 x (UScalar.cast .U32 i) (.inl rfl) hx (by omega)

theorem inputs_spec (k : U32) (m : Usize) (hm : b.nodes.val.length + m.val ≤ 2 ^ 18) (hu : b.users.val.length = b.nodes.val.length) :
    list.circuit.Builder.inputs b k m ⦃ r => r.nodes.val.map nodeOf = b.nodes.val.map nodeOf ++ (List.range m.val).map (⟨k.val, ·, 0, 0⟩) ∧
      r.users.val = b.users.val ++ .replicate m.val (.new U32) ∧ r.row_bits = b.row_bits ∧ r.key_bits = b.key_bits ⦄ := by
  unfold list.circuit.Builder.inputs list.circuit.Builder.inputs_loop
  refine each_loop _ (fun m (r : list.circuit.Builder) => r.nodes.val.map nodeOf = b.nodes.val.map nodeOf ++
    (List.range m).map (⟨k.val, ·, 0, 0⟩) ∧ r.users.val = b.users.val ++ .replicate m (.new U32) ∧ r.row_bits = b.row_bits ∧
      r.key_bits = b.key_bits) 0#usize m b (by simp) ⟨by simp, by simp, rfl, rfl⟩ ?_ fun _ _ _ e => ?_
  swap
  · simp [list.circuit.Builder.inputs_loop.body, e]
  rintro i it it' r hi e ⟨h1, h2, h3⟩
  have := usize_big
  have := congrArg List.length h1
  have := congrArg List.length h2
  simp only [List.length_map, List.length_append, List.length_range, List.length_replicate] at *
  loop_body list.circuit.Builder.inputs_loop.body e
  step as ⟨u, hu⟩; step as ⟨v, hv⟩
  exact ⟨_, rfl, by simp [hu, h1, nodeOf, List.range_succ, cast_index i (by omega)], by simp [hv, h2, List.replicate_succ'], h3⟩
@[step] theorem new_spec (r k : Usize) (h : r.val + k.val < 2 ^ 18) :
    list.circuit.Builder.new r k ⦃ b => Sim r.val k.val (r.val + k.val + 1) b (inputs r.val k.val) ⦄ := by
  have := usize_big
  unfold list.circuit.Builder.new
  simp only [global_simps]
  refine spec_bind (inputs_spec _ _ (by simp; omega) rfl) fun a ⟨a1, a2, a3, a4⟩ => ?_
  have : a.nodes.val.length = r.val := by simpa using congrArg List.length a1
  step as ⟨i, hi⟩
  refine spec_mono (inputs_spec _ _ (by omega) (by simp [a2, this])) fun c ⟨c1, c2, c3, c4⟩ =>
    ⟨by simp [c1, a1, hi, inputs], wf_inputs, length_inputs.le, by simp [*], by simp [*], by simp [*, length_inputs, add_assoc], fun j l => ?_⟩
  rw [length_inputs] at l
  rw [c2, a2, usersOf, List.filter_eq_nil_iff.2 fun j m => ?_]
  · simp [hi, show j < r.val + (k.val + 1) by omega, nats]
  · rw [get_inputs (by simpa [length_inputs, Nat.lt_succ_iff] using m)]; split <;> simp
@[step] theorem wires_spec (a m : Usize) (h : a.val + m.val ≤ 2 ^ 18) : list.circuit.wires a m ⦃ r => nats r.val = .range' a.val m.val ⦄ := by
  have := usize_big
  refine each_loop _ (fun m (r : alloc.vec.Vec U32) => nats r.val = .range' a.val m) _ _ _ (by simp) rfl ?_
    fun _ _ _ e => by simp [list.circuit.wires_loop.body, e]
  rintro i it it' r hi e h1
  have : r.val.length = i.val := by simpa using congrArg List.length h1
  loop_body list.circuit.wires_loop.body e
  step as ⟨u, hu⟩; step as ⟨v, hv⟩
  exact ⟨_, rfl, by rw [hv, nats_append, h1, List.range'_concat]; simp [nats, cast_index u (by omega), hu]⟩
/-- The gates of one kind and depth among the first k nodes. -/
def upTo (ns : List Node) (kind d k : ℕ) : List ℕ := (List.range k).filter fun i => ns[i]!.kind = kind ∧ ns[i]!.depth = d
theorem upTo_succ (kind d k) : upTo ns kind d (k + 1) = upTo ns kind d k ++ if ns[k]!.kind = kind ∧ ns[k]!.depth = d then [k] else [] := by
  rw [upTo, List.range_succ, List.filter_append, upTo, List.filter_singleton]; simp only [Bool.cond_decide]
theorem finish_spec {top} (h : Sim rows keys (2 ^ 18) b ns) (o : alloc.vec.Vec U32) (ho : ∀ w ∈ nats o.val, w < ns.length)
    (hd : ∀ i < ns.length, ns[i]!.depth ≤ top) (ht : ∃ i < ns.length, ns[i]!.depth = top) :
    list.circuit.Builder.finish b o ⦃ c => Holds c rows keys top (ns, nats o.val) ⦄ := by
  have := usize_big; have := h.len
  have nl : b.nodes.val.length = ns.length := by simp [← h.nodes]
  unfold list.circuit.Builder.finish
  refine spec_bind (each_loop _ (fun k (l : alloc.vec.Vec list.circuit.Layer) => (∀ i < k, ns[i]!.depth < l.val.length) ∧
    l.val.length ≤ min k (top + 1) ∧ ∀ d < l.val.length, nats l.val[d]!.ands.val = upTo ns 3 d k ∧ nats l.val[d]!.xors.val = upTo ns 2 d k)
    _ _ _ (by simp) (by simp) ?_ fun _ _ _ e => by simp [list.circuit.Builder.finish_loop.body, e]) fun l ⟨l1, l2, l3⟩ => ?_
  · rintro i it it' l hi e ⟨l1, l2, l3⟩
    have hi : i.val < ns.length := by simpa [nl] using hi
    loop_body list.circuit.Builder.finish_loop.body e
    step as ⟨x, hx⟩
    have v : ns[i.val]! = nodeOf x := by rw [node_at h.nodes hi, hx]
    have k : ns[i.val]!.kind = x.kind.val := by rw [v]; rfl
    have d : (UScalar.cast .Usize x.depth).val = ns[i.val]!.depth := by rw [v, cast_wire]; rfl
    generalize UScalar.cast .Usize x.depth = p at *
    have := hd _ hi
    have : p.val ≤ l.val.length := by
      by_cases c : rows + keys < i.val
      · obtain ⟨g1, g2, g3, g4⟩ := h.wf.gates _ c hi
        have := l1 _ g3; have := l1 _ (g2.trans_lt g3); omega
      · rw [d, h.wf.input (not_lt.1 c)]; split <;> simp
    have o : (if p = l.len then l.push ⟨.new U32, .new U32⟩ else ok l) ⦃ m => p.val < m.val.length ∧ l.val.length ≤ m.val.length ∧
        m.val.length ≤ min (i.val + 1) (top + 1) ∧
        ∀ d < m.val.length, nats m.val[d]!.ands.val = upTo ns 3 d i ∧ nats m.val[d]!.xors.val = upTo ns 2 d i ⦄ := by
      split
      · next c =>
        have c : p.val = l.val.length := by simp [c]
        step as ⟨m, hm⟩
        refine ⟨by simp [hm, c], by simp [hm], by simp [hm]; omega, fun j lt => ?_⟩
        rw [hm] at lt ⊢
        rw [push_at _ _ _ (by simpa [Nat.lt_succ_iff] using lt)]
        split
        · have z (k) : upTo ns k j i = [] := List.filter_eq_nil_iff.2 fun a m => by
            have := l1 a (List.mem_range.1 m)
            simp only [decide_eq_true_eq]; omega
          rw [z, z]; exact ⟨rfl, rfl⟩
        · exact l3 j (by simp at lt; omega)
      · next c =>
        have c : p.val ≠ l.val.length := fun e => c (UScalar.eq_of_val_eq (by simpa using e))
        exact (spec_ok _).2 ⟨by omega, le_rfl, by omega, l3⟩
    refine spec_bind o fun m ⟨m1, m2, m3, m4⟩ => ?_
    have deep : ∀ j < i.val + 1, ns[j]!.depth < m.val.length := fun j lt => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 lt with c | rfl
      exacts [(l1 j c).trans_le m2, d ▸ m1]
    have short (k) : (upTo ns k p.val i).length ≤ i := (List.length_filter_le ..).trans (by simp)
    have a1 := short 3; have a2 := short 2
    rw [← (m4 _ m1).1, nats_length] at a1
    rw [← (m4 _ m1).2, nats_length] at a2
    have ci := cast_index i (by omega)
    split
    · next c =>
      have c : ns[i.val]!.kind = 3 := by rw [k, c]; rfl
      step as ⟨y, back, hy, hb⟩
      subst hy
      step as ⟨z, hz⟩
      refine ⟨_, rfl, by simpa [hb] using deep, by simpa [hb] using m3, fun j lt => ?_⟩
      rw [hb] at lt ⊢
      have := m4 j (by simpa using lt)
      rw [set_at m1, upTo_succ, upTo_succ, c, ← d]
      split
      · next o => subst o; simp [hz, this, -List.getElem!_eq_getElem?_getD]; simp [nats, ci]
      · next o => simp [this, Ne.symm o, -List.getElem!_eq_getElem?_getD]
    split
    · next c =>
      have c : ns[i.val]!.kind = 2 := by rw [k, c]; rfl
      step as ⟨y, back, hy, hb⟩
      subst hy
      step as ⟨z, hz⟩
      refine ⟨_, rfl, by simpa [hb] using deep, by simpa [hb] using m3, fun j lt => ?_⟩
      rw [hb] at lt ⊢
      have := m4 j (by simpa using lt)
      rw [set_at m1, upTo_succ, upTo_succ, c, ← d]
      split
      · next o => subst o; simp [hz, this, -List.getElem!_eq_getElem?_getD]; simp [nats, ci]
      · next o => simp [this, Ne.symm o, -List.getElem!_eq_getElem?_getD]
    · refine (spec_ok _).2 ⟨_, rfl, deep, m3, fun j lt => ?_⟩
      rw [upTo_succ, upTo_succ, k, if_neg (by scalar_tac), if_neg (by scalar_tac), List.append_nil, List.append_nil]
      exact m4 j lt
  · simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, nl] at l1 l2 l3
    obtain ⟨i, t1, t2⟩ := ht
    have := l1 i t1
    refine (spec_ok _).2 ⟨⟨h.wf.start, h.len, h.wf.gates⟩, h.nodes, rfl, ho, h.rowBits, h.keyBits, fun x m => ?_, by dsimp only; omega,
      fun d lt => by simpa only [getElem!_pos l.val d lt, upTo, gatesAt] using l3 d lt⟩
    obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem m
    simpa [show j < ns.length from lt] using hd j lt
end VrfRefine.Rotatable.Build
