import VrfRefine.AsconRing.Proof.Table
/-! # The affine layers, and the sum of the constraints at a point -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el bitsOf words_lawful)
open Common (Bytes)
open Vrf.Ascon (Lane State layer sbox unbox const unlin lin chiBox_bits chiUnbox_bits)

/-! ## The affine layers -/
abbrev bits (s : vrf_primitives.ascon.State U64) : State (ZMod 2) := Primitives.lanes bitsOf s
abbrev lifted (s : State (ZMod 2)) : State (Gf 128) := Vrf.Ascon.map inK s
def box {K : Type} [CommRing K] : Bool → (Fin 5 → K) → Fin 5 → K | true => unbox | false => sbox
def keyLanes {K : Type} [CommRing K] : Bool → Lane K → Lane K → Lane K → State K | true => outLanes | false => inLanes
/-- The affine map that A holds. -/
def form (A : circuit.AffineState) (a b c z : Lane (Gf 128)) : State (Gf 128) := fun i j => lifted (bits A.constant) i j +
  lifted (bits A.k1) i j * a j + lifted (bits A.k2) i j * b j + lifted (bits A.k3) i j * c j + lifted (bits A.k1_and_k2) i j * z j
theorem layer_run (b s x y z) : circuit.layer b s x y z ⦃ t =>
    bits t = layer (box b) (bits s + keyLanes b (bitsOf x) (bitsOf y) (bitsOf z)) ⦄ := by
  have := words_lawful
  unfold circuit.layer
  cases b <;> simp only [Bool.false_eq_true, if_true, if_false]
  · step with start_run this as ⟨t, ht⟩
    step as ⟨u, hu⟩
    rw [bits, hu, ht, chiBox_bits]; rfl
  · step with output_run this as ⟨t, ht⟩
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    rw [bits, hv, hu, ht, chiUnbox_bits]; rfl
theorem lifted_layer (b s) (x y z : ZMod 2) : lifted (layer (box b) (s + keyLanes b (fun _ => x) (fun _ => y) fun _ => z)) =
    layer (box b) (lifted s + keyLanes b (fun _ => inK x) (fun _ => inK y) fun _ => inK z) := by
  have : lifted (keyLanes b (fun _ => x) (fun _ => y) fun _ => z) = keyLanes b (fun _ => inK x) (fun _ => inK y) fun _ => inK z := by
    funext i j; cases b <;> fin_cases i <;> simp [keyLanes, inLanes, outLanes, Vrf.Ascon.map]
  rw [← this]; cases b <;> simp [box]
theorem of_run (b s) : circuit.AffineState.of b s ⦃ A =>
    ∀ k z, form A k.k1 k.k2 (half k.k3) z = affine (box b) (keyLanes b) (lifted (bits s)) k z ⦄ := by
  have := words_lawful
  have h0 : bitsOf 0#u64 = fun _ => 0 := by decide +kernel
  have h1 : bitsOf (~~~0#u64) = fun _ => 1 := by decide +kernel
  simp only [circuit.AffineState.of, lift, bind_tc_ok]
  iterate 5 step with layer_run
  step*
  intro k z
  simp only [bits] at *
  funext i j
  simp only [form, affine, bits, *, Vrf.Ascon.map_add, lifted_layer, map_zero, map_one, Pi.add_apply]
theorem affine_run (A k z) : circuit.AffineState.evaluate A k z ⦃ s =>
    Primitives.lanes wires s = form A (wires k.k1) (wires k.k2) (wires k.k3) (wires z) ⦄ := by
  unfold circuit.AffineState.evaluate circuit.AffineState.evaluate_loop
  step with from_bits_run as ⟨o, _⟩
  simp only [then_ok]
  refine index_loop _ (fun n q => q.1 = A ∧ ∀ i : Fin 5, i.val < n →
    Primitives.lanes wires q.2 i = form A (wires k.k1) (wires k.k2) (wires k.k3) (wires z) i) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨_, w⟩ hi e ⟨rfl, h⟩
    simp only [circuit.AffineState.evaluate_loop.body, e, bind_tc_ok]
    have hi : i.val < 5 := hi
    step
    step with from_bits_run
    iterate 4 (step; step; step with xor_run)
    step as ⟨y, hy⟩
    refine ⟨_, rfl, rfl, fun n hn => ?_⟩
    simp only [Primitives.lanes, hy, Array.set_val_eq, List.getElem_set]
    split_ifs with c
    · obtain rfl : n = ⟨i, hi⟩ := Fin.ext c.symm
      clear c
      simp only [*]; rfl
    · exact h n (by omega)
  · rintro it it' ⟨_, w⟩ e ⟨rfl, h⟩
    simp only [circuit.AffineState.evaluate_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, funext fun i => h i i.2⟩
theorem first_run (a) : circuit.AffineState.first a ⦃ A =>
    ∀ k z, form A k.k1 k.k2 (half k.k3) z = affine sbox inLanes (lifted (state a) + const 0) k z ⦄ := by
  have := words_lawful
  unfold circuit.AffineState.first
  step as ⟨s, hs⟩
  refine spec_mono (of_run _ _) fun A h k z => ?_
  rw [h, bits, hs, state_eq, lifted, Vrf.Ascon.map_add, Vrf.Ascon.map_const]; rfl
theorem last_layer_run (a) : circuit.AffineState.last a ⦃ A =>
    ∀ k z, form A k.k1 k.k2 (half k.k3) z = affine unbox outLanes (unlin (lifted (state a))) k z ⦄ := by
  have := words_lawful
  unfold circuit.AffineState.last
  step as ⟨s, hs⟩
  refine spec_mono (of_run _ _) fun A h k z => ?_
  rw [h, bits, hs, state_eq, lifted, Vrf.Ascon.map_unlin]; rfl

/-! ## The sum -/
theorem weights_of_bits_run (w : Slice U128) (h : w.val.length = 3) : circuit.weights_of_bits w ⦃ a =>
    ∀ n < 320, el a.val[n]! = el w.val[n / 128]! * Gf.ofWord (2 ^ (n % 128)) ⦄ := by
  unfold circuit.weights_of_bits circuit.weights_of_bits_loop circuit.STATE_BITS
  refine spec_mono (fill_loop _ (fun n v => el v = el w.val[n / 128]! * Gf.ofWord (2 ^ (n % 128))) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e _ _
    simp only [circuit.weights_of_bits_loop.body, e, bind_tc_ok]
    step*
    refine ⟨_, ?_, by rw [a_post]⟩
    rw [g1_post, g_post, get_bang, i1_post, el_eq i3, i3_post, Nat.one_shiftLeft, i2_post, Nat.mod_eq_of_lt]
    simpa [U128.size, U128.numBits] using Nat.pow_lt_pow_right (a := 2) one_lt_two (Nat.mod_lt i.val (by decide : 0 < 128))
  · intro it it' x e
    simp [circuit.weights_of_bits_loop.body, e]
  · exact fun r h n hn => h.1 n (Nat.zero_le _) hn
theorem boolean_run (p : Slice U128) (w : alloc.vec.Vec U128) (s) (hp : p.val.length = 1195) (hw : w.val.length = 2544) :
    circuit.Constraints.evaluate_loop ⟨0#usize, 1195#usize⟩ p w s ⦃ r =>
      el r = el s + ∑ n ∈ range 1195, el w.val[1349 + n]! * (el p.val[n]! * el p.val[n]! + el p.val[n]!) ⦄ := by
  unfold circuit.Constraints.evaluate_loop
  refine index_loop _ (fun k r => el r = el s + ∑ n ∈ range k, el w.val[1349 + n]! * (el p.val[n]! * el p.val[n]! + el p.val[n]!))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h
    simp only [circuit.Constraints.evaluate_loop.body, circuit.BOOLEAN, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, ?_⟩
    simp only [*, get_bang, sum_range_succ, add_assoc]
  · intro it it' x e h
    simp only [circuit.Constraints.evaluate_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- c was made for the public data u. -/
structure Made (c : circuit.Constraints) (u : Public c10 (ZMod 2)) : Prop where
  weights : c.weights.val.length = 2544
  input : ∀ k z, form c.input_1 k.k1 k.k2 (half k.k3) z = affine sbox inLanes (lifted u.hIn + const 0) k z
  value : ∀ k z, form c.input_11 k.k1 k.k2 (half k.k3) z = affine unbox outLanes (unlin (lifted u.v)) k z
  key : ∀ k z, form c.key_1 k.k1 k.k2 (half k.k3) z = affine sbox inLanes (lifted u.hKey + const 0) k z
  spread : ∀ n < 320, el c.public_key_weights.val[n]! = el c.weights.val[1346 + n / 128]! * Gf.ofWord (2 ^ (n % 128))
  places : c.table.val.length = 1152
  table : ∀ i, el c.table.val[(finPiFinEquiv i).val]! = ∑ r : Fin 3, pack setup.β (lifted (u.table i)) r * el c.weights.val[1346 + r.val]!
theorem evaluate_run {c u} (h : Made c u) (p : Slice U128) (hp : p.val.length = 1195) : circuit.Constraints.evaluate c p ⦃ r =>
    el r = ∑ k, el c.weights.val[check k]! * constraint setup.β u k fun w => el p.val[wire w]! ⦄ := by
  have hw := h.weights
  have law := wires_lawful
  rw [sum_constraint (fun n => el c.weights.val[n]!) fun n => el p.val[n]!]
  obtain ⟨w, e⟩ : ∃ w : Wires c10 (Gf 128), w = .read fun w => el p.val[wire w]! := ⟨_, rfl⟩
  rw [← e]
  simp only [circuit.Constraints.evaluate, circuit.STATE_BITS, circuit.K2, circuit.K3, circuit.K1_AND_K2, circuit.INPUT_6,
    circuit.KEY_6, circuit.KEY_11, circuit.SELECTOR, circuit.GAPS, circuit.ONE_HOT, ring.ONE_HOT_CONSTRAINTS, params.SELECTOR_BITS,
    WITNESS_BITS_eq, bind_tc_ok, lift, add_ok (a := 1184#usize) (b := 11#usize) 1195#usize (by simp),
    add_ok (a := 64#usize) (b := 320#usize) 384#usize (by simp), mul_ok (a := 2#usize) (b := 320#usize) 640#usize (by simp),
    add_ok (a := 64#usize) (b := 640#usize) 704#usize (by simp), mul_ok (a := 3#usize) (b := 320#usize) 960#usize (by simp),
    add_ok (a := 64#usize) (b := 960#usize) 1024#usize (by simp), add_ok (a := 1344#usize) (b := 2#usize) 1346#usize (by simp)]
  refine spec_bind (read_run _ _ _ (by rw [hp]; decide) (by decide)) fun k1 h1 => ?_
  refine spec_bind (read_run _ _ _ (by rw [hp]; decide) (by decide)) fun k2 h2 => ?_
  refine spec_bind (read_run _ _ _ (by rw [hp]; decide) (by decide)) fun k3 h3 => ?_
  refine spec_bind (read_run _ _ _ (by rw [hp]; decide) (by decide)) fun z hz => ?_
  refine spec_bind (read_state_run _ _ (by rw [hp]; decide)) fun a6 ha => ?_
  refine spec_bind (read_state_run _ _ (by rw [hp]; decide)) fun b6 hb => ?_
  refine spec_bind (read_state_run _ _ (by rw [hp]; decide)) fun b11 hc => ?_
  replace h1 : wires k1 = w.k.k1 := by rw [h1, e]; exact funext fun j => (if_pos j.val_lt).trans (congrArg (fun n : ℕ => el p.val[n]!) (Nat.zero_add _))
  replace h2 : wires k2 = w.k.k2 := by rw [h2, e]; exact funext fun j => if_pos j.val_lt
  replace h3 : wires k3 = half w.k.k3 := by rw [h3, e]; exact funext fun j => (dite_eq_ite ..).symm
  replace hz : wires z = w.z := by rw [hz, e]; exact funext fun j => if_pos j.val_lt
  replace ha : Primitives.lanes wires a6 = w.in6 := by rw [ha, e]; rfl
  replace hb : Primitives.lanes wires b6 = w.key6 := by rw [hb, e]; rfl
  replace hc : Primitives.lanes wires b11 = w.key11 := by rw [hc, e]; rfl
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec _ _ (by decide) hp.ge) fun s ⟨hs, hs'⟩ => ?_
  replace hs : ∀ n < 11, s.val[n]! = p.val[1184 + n]! := fun n hn => by rw [hs]; exact slice_bang _ (show 1184 + n < 1195 by omega)
  have es : w.s = fun (a : Fin 9) (j : Fin (c10 a)) => el s.val[offset a + j]! := by
    rw [e]; funext a j; rw [hs _ (sel_lt ⟨a, j⟩), ← wire_s ⟨a, j⟩]; rfl
  clear e
  refine spec_bind (and_run _ _) fun x hx => ?_
  refine spec_bind (xor_run _ _) fun y hy => ?_
  refine spec_bind (alloc.vec.Vec.index_RangeTo_spec _ _ (le_trans (by decide) hw.ge)) fun t ⟨ht, ht'⟩ => ?_
  refine spec_bind (dot_spec _ _ (ht'.trans (by simp))) fun s0 h0 => ?_
  replace h0 : el s0 = ∑ j : ZMod 64, el c.weights.val[j.val]! * (w.z + w.k.k1 * w.k.k2) j := by
    rw [h0, show t.val.length = 64 from ht', ← sum_lane, ← hz, ← h1, ← h2, ← hx, ← hy]
    exact sum_congr rfl fun j _ => by rw [ht, slice_bang _ (by exact (Nat.zero_add _).trans_lt j.val_lt), Nat.zero_add, Array.val_to_slice]; rfl
  refine spec_bind (affine_run _ _ _) fun u1 f1 => ?_
  refine spec_bind (Primitives.linear_spec _ _ law) fun v1 l1 => ?_
  refine spec_bind (affine_run _ _ _) fun u2 f2 => ?_
  refine spec_bind (Primitives.add_constant_spec _ _ _ law (by decide)) fun v2 l2 => ?_
  refine spec_bind (affine_run _ _ _) fun u3 f3 => ?_
  refine spec_bind (Primitives.linear_spec _ _ law) fun v3 l3 => ?_
  rw [f1, h1, h2, h3, h.input] at l1
  rw [f2, h1, h2, h3, h.value] at l2
  rw [f3, h1, h2, h3, h.key] at l3
  refine spec_bind (gap_run _ _ _ (by decide)) fun x1 gx1 => ?_
  refine spec_bind (weigh_run _ _ _ (by rw [deref_val, hw]; decide)) fun y1 gy1 => ?_
  refine spec_bind (add_assign_spec _ _) fun s1 e1 => ?_
  refine spec_bind (gap_run _ _ _ (by decide)) fun x2 gx2 => ?_
  refine spec_bind (weigh_run _ _ _ (by rw [deref_val, hw]; decide)) fun y2 gy2 => ?_
  refine spec_bind (add_assign_spec _ _) fun s2 e2 => ?_
  refine spec_bind (gap_run _ _ _ (by decide)) fun x3 gx3 => ?_
  refine spec_bind (weigh_run _ _ _ (by rw [deref_val, hw]; decide)) fun y3 gy3 => ?_
  refine spec_bind (add_assign_spec _ _) fun s3 e3 => ?_
  refine spec_bind (gap_run _ _ _ (by decide)) fun x4 gx4 => ?_
  refine spec_bind (weigh_run _ _ _ (by rw [deref_val, hw]; decide)) fun y4 gy4 => ?_
  refine spec_bind (add_assign_spec _ _) fun s4 e4 => ?_
  refine spec_bind (alloc.vec.Vec.index_Range_spec _ _ (by decide) (le_trans (by decide) hw.ge)) fun o ⟨ho, ho'⟩ => ?_
  refine spec_bind (one_hot_run _ hs') fun m ⟨m0, m1⟩ => ?_
  refine spec_bind (dot_spec _ _ (ho'.trans (by simp))) fun g hg => ?_
  replace hg : el g = el c.weights.val[1344]! * (el p.val[1185]! * el p.val[1184]!) +
      el c.weights.val[1345]! * (el p.val[1187]! * el p.val[1186]!) := by
    rw [hg, show o.val.length = 2 from ho', sum_range_succ, sum_range_one, Array.val_to_slice, m0, m1, ho,
      slice_bang _ (by decide), slice_bang _ (by decide), hs 0 (by decide), hs 1 (by decide), hs 2 (by decide), hs 3 (by decide)]
    rfl
  refine spec_bind (add_assign_spec _ _) fun s5 e5 => ?_
  refine spec_bind (finish_run law _ _ _) fun f hf => ?_
  refine spec_bind (weigh_run _ _ _ (by simp)) fun q hq => ?_
  replace hq : el q = ∑ i : Fin 5, ∑ j : ZMod 64, el c.weights.val[1346 + (64 * i.val + j.val) / 128]! *
      Gf.ofWord (2 ^ ((64 * i.val + j.val) % 128)) * Primitives.lanes wires f i j := by
    rw [hq]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [Array.val_to_slice, ← h.spread _ (by have := j.val_lt; omega), show (0#usize).val = 0 from rfl, Nat.zero_add]
  refine spec_bind (add_assign_spec _ _) fun s6 e6 => ?_
  refine spec_bind (look_up_run _ _ hs' (by rw [deref_val, h.places])) fun l hl => ?_
  refine spec_bind (add_assign_spec _ _) fun s7 e7 => ?_
  refine spec_mono (boolean_run _ _ _ hp hw) fun r hr => ?_
  simp only [deref_val, h.table] at hl gy1 gy2 gy3 gy4
  rw [hr, e7, e6, e5, e4, e3, e2, e1, h0, gy1, gy2, gy3, gy4, gx1, gx2, gx3, gx4, l1, l2, l3, hg, hq, hf, hl, ← es, ha, hb, hc,
    h1, h2, hz]
  rfl
end VrfRefine.AsconRing
