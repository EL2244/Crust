import VrfRefine.AsconRing.Proof.Evaluate
import VrfRefine.AsconRing.Proof.Selector
/-! # The constraints, the witness and the ring -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el bitsOf)
open Common (Bytes)
open Vrf.Ascon (fwd)
variable [X : Ext] {u : params.Suite} {T : Tables}

/-- c evaluates φ. -/
def Evals (c : circuit.Constraints) (φ : (Wire c10 → Gf 128) → Gf 128) : Prop :=
  ∀ p : Slice U128, p.val.length = 1195 → circuit.Constraints.evaluate c p ⦃ r => el r = φ fun w => el p.val[wire w]! ⦄
theorem Made.evals {c u} (h : Made c u) {g : Check c10 ⊕ Wire c10 → Gf 128} (hg : ∀ k, el c.weights.val[check k]! = g k) :
    Evals c fun x => ∑ k, g k * constraint setup.β u k x :=
  fun p hp => spec_mono (evaluate_run h p hp) fun _ e => e.trans (sum_congr rfl fun k _ => by rw [hg])
theorem constraints_spec (hX : Computes X u T) {s : proof.Statement} {R} (hs : s.suite = u) (hR : Loaded X s.ring R) (v h) :
    circuit.Constraints.new s v h ⦃ c => Evals c fun x => ∑ k, T.g (.chi (digest h)) k *
      constraint setup.β (setup.data (T.st R (input s.input) (bytes s.message.val) (state v))) k x ⦄ := by
  simp only [circuit.Constraints.new, oracle.constraint_weights, oracle.input_point, oracle.key_point, circuit.PACKED_KEY,
    ring.PACKED_KEY_LEN, hs, add_ok (a := 1346#usize) (b := 3#usize) 1349#usize (by simp), bind_tc_ok]
  refine spec_bind (hX.weights h) fun w ⟨hw, hw'⟩ => ?_
  refine spec_bind (alloc.vec.Vec.index_Range_spec _ _ (by decide) (le_trans (by decide) hw.ge)) fun k ⟨hk, hl⟩ => ?_
  replace hk : ∀ n < 3, k.val[n]! = w.val[1346 + n]! := fun n hn => by rw [hk]; exact slice_bang _ (show 1346 + n < 1349 by omega)
  refine spec_bind (hX.point _) fun a ha => ?_
  refine spec_bind (first_run _) fun A hA => ?_
  refine spec_bind (last_layer_run _) fun B hB => ?_
  refine spec_bind (hX.key) fun b hb => ?_
  refine spec_bind (first_run _) fun C hC => ?_
  refine spec_bind (weights_of_bits_run _ hl) fun m hm => ?_
  refine spec_bind (table_run _ hR.size _ hl) fun t ⟨ht, ht'⟩ => ?_
  have : Made ⟨A, B, C, w, m, t⟩ (setup.data (T.st R (input s.input) (bytes s.message.val) (state v))) := by
    refine ⟨hw, by rw [ha] at hA; exact hA, hB, by rw [hb] at hC; exact hC, fun n hn => by rw [hm n hn, hk _ (by omega)], ht, fun i => ?_⟩
    rw [ht' _ (places ▸ (finPiFinEquiv i).2)]
    refine sum_congr rfl fun r _ => ?_
    rw [hk _ r.2]
    exact congrArg (fun z => pack setup.β (lifted z) r * _) (hR.keys (setup.place i))
  exact (spec_ok _).2 (this.evals hw')
set_option exponentiation.threshold 1200 in
theorem witness_spec (hX : Computes X u T) (k : keys.SecretKey) (hk : k.k3.val < 2 ^ 32) (x) (s : U64) (i : Digits c10)
    (hs : ∀ p : Σ a, Fin (c10 a), bit s.val (wire (.s p) - 1184) = selector i p.1 p.2) : circuit.Witness.new k x s ⦃ w =>
      words w.val < 2 ^ 1195 ∧ label w = (Wires.honest (T.H none) (T.H (some (input x))) (key k).key i).write ⦄ := by
  obtain ⟨e1, e2, e3⟩ := key_lanes k hk
  simp only [circuit.Witness.new, oracle.input_point, oracle.key_point, circuit.K2, circuit.K3, circuit.K1_AND_K2, circuit.INPUT_6,
    circuit.KEY_6, circuit.KEY_11, circuit.SELECTOR, params.SELECTOR_BITS, lift, bind_tc_ok, then_ok]
  refine spec_bind (hX.point _) fun a ha => ?_
  refine spec_bind (start_key k hk _) fun a0 ha0 => ?_
  refine spec_bind (forwards_state _ _ _ (by decide)) fun a6 ha6 => ?_
  refine spec_bind (hX.key) fun b hb => ?_
  refine spec_bind (start_key k hk _) fun b0 hb0 => ?_
  refine spec_bind (forwards_state _ _ _ (by decide)) fun b6 hb6 => ?_
  refine spec_bind (forwards_state _ _ _ (by decide)) fun b11 hb11 => ?_
  refine spec_bind (zero_spec _) fun w0 h0 => ?_
  refine spec_bind (put_spec _ _ _ _ (by decide) (le_trans (by decide) usize_big) (by decide)) fun w1 h1 => ?_
  refine spec_bind (put_spec _ _ _ _ (by decide) (le_trans (by decide) usize_big) (by decide)) fun w2 h2 => ?_
  refine spec_bind (put_spec _ _ _ _ (by decide) (le_trans (by decide) usize_big) (by decide)) fun w3 h3 => ?_
  refine spec_bind (put_spec _ _ _ _ (by decide) (le_trans (by decide) usize_big) (by decide)) fun w4 h4 => ?_
  refine spec_bind (put_state_run _ _ _ (by decide)) fun w5 h5 => ?_
  refine spec_bind (put_state_run _ _ _ (by decide)) fun w6 h6 => ?_
  refine spec_bind (put_state_run _ _ _ (by decide)) fun w7 h7 => ?_
  refine spec_mono (put_spec _ _ _ _ (by decide) (le_trans (by decide) usize_big) (by decide)) fun w8 h8 => ?_
  simp only [UScalar.ofNatCore_val_eq] at h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨l, -, n1⟩ := above h1 (by rw [h0]; decide)
  obtain ⟨l, o2, n2⟩ := above h2 l
  obtain ⟨l, o3, n3⟩ := above h3 l
  obtain ⟨l, o4, n4⟩ := above h4 l
  obtain ⟨l, o5, n5⟩ := above h5 l
  obtain ⟨l, o6, n6⟩ := above h6 l
  obtain ⟨l, o7, n7⟩ := above h7 l
  obtain ⟨l, o8, n8⟩ := above h8 l
  refine ⟨l, funext fun n => ?_⟩
  have z : bitsOf (k.k1 &&& k.k2) = (key k).key.k1 * (key k).key.k2 := by rw [← e1, ← e2]; exact Vrf.Ascon.lane_and _ _
  replace ha6 : state a6 = fwd 0 6 (T.H (some (input x)) + (key k).key.in) := by rw [ha6, ha0, ha]; rfl
  replace hb6 : state b6 = fwd 0 6 (T.H none + (key k).key.in) := by rw [hb6, hb0, hb]; rfl
  replace hb11 : state b11 = fwd 0 11 (T.H none + (key k).key.in) := by rw [hb11, hb6]; rfl
  simp only [label, Wires.honest, ← z, ← ha6, ← hb6, ← hb11, bit]
  rcases n with j | j | j | j | ⟨g, r, j⟩ | p
  · have := j.val_lt
    simp (disch := omega) only [wire, o8, o7, o6, o5, o4, o3, o2, n1, Wires.write, ← e1]; rfl
  · have := j.val_lt
    simp (disch := omega) only [wire, o8, o7, o6, o5, o4, o3, n2, Wires.write, ← e2, Nat.add_sub_cancel_left]; rfl
  · simp (disch := omega) only [wire, o8, o7, o6, o5, o4, n3, Wires.write, Nat.add_sub_cancel_left]
    have := congrFun e3 (j.val : ℕ)
    simp only [half, bitsOf, Vrf.Ascon.lane, ZMod.val_natCast, Nat.mod_eq_of_lt (show j.val < 64 by omega), j.2, dif_pos] at this
    exact this
  · have := j.val_lt
    simp (disch := omega) only [wire, o8, o7, o6, o5, n4, Wires.write, Nat.add_sub_cancel_left]; rfl
  · have := j.val_lt
    obtain rfl | rfl | rfl : g = 0 ∨ g = 1 ∨ g = 2 := by revert g; decide
    all_goals
      simp (disch := omega) only [wire, Fin.val_zero, Fin.val_one, Fin.val_two, o8, o7, o6, n5, n6, n7, Wires.write]
      simp [state, block, bit, add_assoc]
  · rw [n8 _ (by rw [wire_s]; omega) (wire_lt _)]; exact hs p
theorem selector_for_spec {r R} (hR : Loaded X r R) (k : keys.PublicKey) : ring.Ring.selector_for r k ⦃ o => match o with
    | .Ok s => ∃ i, R i = state k ∧ (∀ j > i, R j ≠ state k) ∧
        ∀ p : Σ a, Fin (c10 a), bit s.val (wire (.s p) - 1184) = selector (setup.digits i) p.1 p.2
    | .Err e => e = .NotInRing ∧ ∀ i, R i ≠ state k ⦄ := by
  unfold ring.Ring.selector_for
  step with search_run as ⟨s, f, hf, h⟩
  have e : ∀ i : Fin 1024, R i = state k ↔ r.keys.val[i.val]! = k := fun i => by rw [← hR.keys, state_inj.eq_iff]
  rw [hR.size] at hf h
  have := hf.val
  split
  · refine (spec_ok _).2 ⟨rfl, fun i c => ?_⟩
    rw [if_pos ⟨i, i.2, (e i).1 c⟩] at this
    simp_all
  · obtain ⟨j, hj, ej⟩ : ∃ j < 1024, r.keys.val[j]! = k := by_contra fun c => by rw [if_neg c] at this; scalar_tac
    obtain ⟨i, hi, h1, h2, h3⟩ := h j hj ej
    exact (spec_ok _).2 ⟨⟨i, hi⟩, (e _).2 h1, fun j hj c => h2 j hj j.2 ((e j).1 c), fun p => h3 ▸ picked_selector ⟨i, hi⟩ p⟩
theorem value_spec (hX : Computes X u T) (k : keys.SecretKey) (hk : k.k3.val < 2 ^ 32) (x) :
    keys.SecretKey.value k x ⦃ v => state v = T.value (key k) (input x) ⦄ := by
  unfold keys.SecretKey.value oracle.input_point
  step with Computes.point hX as ⟨a, ha⟩
  exact spec_mono (apply_run k hk a) fun v h => by rw [h, ha]; rfl
theorem loads : Loads u T := fun l hX => by
  unfold ring.Ring.new oracle.ring params.RING_SIZE
  dsimp only
  split
  · exact (spec_ok _).2 ⟨by scalar_tac, rfl⟩
  · have hl : l.val.length = 1024 := by scalar_tac
    step with alloc.slice.Slice.to_vec_spec keys.PublicKey.Insts.CoreCloneClone l (fun _ _ => rfl) as ⟨v, hv⟩
    obtain ⟨a, ha, -⟩ := spec_imp_exists (hX.ring l hl)
    rw [ha, bind_tc_ok]
    subst hv
    exact (spec_ok _).2 ⟨⟨hl, fun _ => rfl, ha⟩, (spec_ok _).2 (Slice.ext _ _ (deref_val v))⟩
theorem evaluates : Evaluates u T := fun k hk hX => ⟨by
  unfold keys.SecretKey.public_key oracle.key_point
  step with Computes.key hX as ⟨a, ha⟩
  step with apply_run k hk as ⟨v, h⟩
  rw [h, ha]; rfl, fun x => by
  unfold keys.SecretKey.evaluate oracle.output
  step with value_spec hX k hk as ⟨v, h⟩
  step with Computes.output hX as ⟨y, hy⟩
  rw [hy, h]; rfl⟩
end VrfRefine.AsconRing
