import VrfRefine.Rotatable.Proof.Keys
import VrfRefine.Rotatable.Proof.Scale
/-! # The crate builds the model's circuit -/
noncomputable section
namespace VrfRefine.Rotatable.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust Vrf.Transparency.Bytes.Gates
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At
variable {rows keys n : ℕ} {b : list.circuit.Builder} {ns : List Node} {x : Built} {s : Slice U32} {long : Bool}

theorem Rep.deref {v : alloc.vec.Vec U32} (h : Rep rows keys n 320 b v.val x) : Rep rows keys n 320 b v.deref.val x := by rwa [deref_val]
theorem num_lane (c : U64) : num (Array.make 5#usize [0#u64, 0#u64, c, 0#u64, 0#u64]).val = c.val <<< 128 := by
  simp [num, nats, Nat.ofDigits, Nat.shiftLeft_eq]; ring
theorem sbox_spec (h : Rep rows keys n 320 b s.val x) (hn : n + 1984 ≤ 2 ^ 18) (r : Usize) (hr : r.val < 12) :
    ascon.circuit.sbox b s r ⦃ o b' _ => Rep rows keys (n + 1984) 320 b' o.val (sbox (rows + keys) x r.val) ⦄ := by
  unfold ascon.circuit.sbox
  simp only [global_simps, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  refine spec_bind (mix_spec h _ _ (by simp) (by simp) (by omega)) fun ⟨_, _⟩ h => ?_
  refine spec_bind (mix_spec h _ _ (by simp) (by simp) (by omega)) fun ⟨_, _⟩ h => ?_
  refine spec_bind (mix_spec h _ _ (by simp) (by simp) (by omega)) fun ⟨_, _⟩ h => ?_
  refine spec_bind (Primitives.round_constant_spec r hr) fun c hc => ?_
  refine spec_bind (add_constant_spec h _ (by omega)) fun ⟨_, _⟩ h => ?_
  refine spec_bind (layer_spec h (by omega) _ rfl) fun ⟨_, _⟩ h => ?_
  refine spec_bind (mix_spec h _ _ (by simp) (by simp) (by omega)) fun ⟨_, _⟩ h => ?_
  refine spec_bind (mix_spec h _ _ (by simp) (by simp) (by omega)) fun ⟨_, _⟩ h => ?_
  refine spec_bind (mix_spec h _ _ (by simp) (by simp) (by omega)) fun ⟨_, _⟩ h => ?_
  refine spec_bind (add_constant_spec h _ (by omega)) fun ⟨_, _⟩ h => ?_
  simp only [uncurry'_pair, num_lane, hc] at h
  rw [sbox_eq]
  exact (spec_ok _).2 h
theorem rounds_spec {v : alloc.vec.Vec U32} (h : Rep rows keys n 320 b v.val x) (hn : n + 33024 ≤ 2 ^ 18) (key : Slice U32) {k m}
    (hk : nats key.val = .range' k m) (hm : 128 ≤ m) (hl : k + m ≤ rows + keys) : ascon.circuit.encrypt_loop ⟨0#usize, 12#usize⟩ b v key
      ⦃ b' o => Rep rows keys (n + 33024) 320 b' o.val ((List.range 12).foldl (init := x) fun x r =>
        linear (if r = 11 then Bytes.add (sbox (rows + keys) x r) 192 (.range' k 128) else sbox (rows + keys) x r)) ⦄ := by
  have kl : key.val.length = m := by simpa using congrArg List.length hk
  unfold ascon.circuit.encrypt_loop
  refine fold_each _ (fun i (p : _ × alloc.vec.Vec U32) y => Rep rows keys (n + 2752 * i) 320 p.1 p.2.val y) (fun x r =>
    linear (if r = 11 then Bytes.add (sbox (rows + keys) x r) 192 (.range' k 128) else sbox (rows + keys) x r)) _ _ _ x h ?_ ?_
  · rintro i it it' ⟨b, o⟩ y hi e r
    have hi : i.val < 12 := hi
    simp only [ascon.circuit.encrypt_loop.body, e, global_simps, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    refine spec_bind (sbox_spec r (by omega) i hi) fun ⟨o, b, _⟩ r => ?_
    simp only [uncurry'_pair] at r
    step as ⟨j, hj⟩
    refine spec_bind (Pₘ := fun p => Rep rows keys (n + 2752 * i.val + 1984 + 128) 320 p.1 p.2.val
      (if i.val = 11 then Bytes.add (sbox (rows + keys) y i) 192 (.range' k 128) else sbox (rows + keys) y i)) ?_ fun ⟨b, o⟩ r => ?_
    · split
      · step as ⟨a, ha⟩; step as ⟨t, ht⟩
        rw [if_pos (by scalar_tac), ← show a.val = 192 from ha]
        exact spec_bind (add_spec r a t (by rw [ht, nats, List.slice, List.drop_zero, List.map_take, ← nats, hk]; simp [hm])
          (by omega) (by omega) (by omega)) fun ⟨_, _⟩ r => (spec_ok _).2 r
      · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 (r.mono (by omega))
    · exact spec_bind (linear_spec (s := o.deref) (Rep.deref r) (by omega)) fun ⟨_, _⟩ r => (spec_ok _).2 ⟨_, rfl, Rep.mono r (by omega)⟩
  · rintro it it' ⟨b, s⟩ e h
    loop_body ascon.circuit.encrypt_loop.body e
    exact ⟨_, rfl, h.mono (by simp)⟩
def starts (long : Bool) (i : ℕ) : ℕ := (if long then [0, 4, 2] else [1, 2, 0])[i]!
theorem encrypt_eq (one k) : encrypt long one x k = (List.range 12).foldl (fun x r =>
    linear (if r = 11 then Bytes.add (sbox one x r) 192 (.range' k 128) else sbox one x r)) (Bytes.add (Bytes.add (Bytes.add x
      (64 * starts long 0) (.range' k 64)) (64 * starts long 1) (.range' (k + 64) 64)) (64 * starts long 2)
      (.range' (k + 128) (keyBits long - 128))) := by
  rw [Bytes.encrypt]
  refine congrArg (List.foldl _ · _) ?_
  cases long
  · rw [show keyBits false - 128 = 0 from rfl, List.range'_zero, Bytes.add.eq_1 _ _ []]; simp [starts]
  · simp [starts, keyBits]
theorem encrypt_spec {v : alloc.vec.Vec U32} (h : Rep rows keys n 320 b v.val x) (hn : n + 33160 ≤ 2 ^ 18) (key : Slice U32) {k}
    (hk : nats key.val = .range' k (keyBits long)) (hl : k + keyBits long ≤ rows + keys) : ascon.circuit.encrypt b v (size long) key
      ⦃ b' o => Rep rows keys (n + 33160) 320 b' o.val (encrypt long (rows + keys) x k) ⦄ := by
  have kl : key.val.length = keyBits long := by simpa using congrArg List.length hk
  have cut (a c) (h : a + c ≤ keyBits long) : nats (key.val.slice a (a + c)) = .range' (k + a) c := by
    rw [nats, List.slice, List.map_take, List.map_drop, ← nats, hk]; simp only [List.drop_range', mul_one, Nat.add_sub_cancel_left]
    exact List.take_range'_of_length_ge (by omega)
  have := VrfRefine.Rotatable.keyBits_range long
  unfold ascon.circuit.encrypt
  rw [encrypt_eq]
  simp only [global_simps, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have : ascon.KeySize.input_lanes (size long) ⦃ a => ∀ i < 3, a.val[i]!.val = starts long i ∧ starts long i < 5 ⦄ := by
    cases long <;> exact (spec_ok _).2 (by decide +kernel)
  step with this as ⟨a, ha⟩
  have h0 := ha 0 (by omega); have h1 := ha 1 (by omega); have h2 := ha 2 (by omega)
  step as ⟨i, hi⟩
  rw [← hi] at h0
  step as ⟨j, hj⟩; step as ⟨t, ht⟩
  refine spec_bind (add_spec h j t (c := 64) (ht ▸ cut 0 64 (by omega)) (by omega) (by omega) (by omega)) fun ⟨_, _⟩ h => ?_
  step as ⟨i, hi⟩
  rw [← hi] at h1
  step as ⟨j', hj'⟩; step as ⟨t, ht⟩
  refine spec_bind (add_spec h j' t (c := 64) (ht ▸ cut 64 64 (by omega)) (by omega) (by omega) (by omega)) fun ⟨_, _⟩ h => ?_
  step as ⟨i, hi⟩
  rw [← hi] at h2
  step as ⟨j'', hj''⟩; step as ⟨t, ht⟩
  refine spec_bind (add_spec h j'' t (k := k + 128) (c := keyBits long - 128) (by rw [ht, nats, List.map_drop, ← nats, hk]; simp)
    (by omega) (by omega) (by omega)) fun ⟨_, _⟩ h => ?_
  simp only [uncurry'_pair, hj, hj', hj'', h0.1, h1.1, h2.1, add_zero] at h
  exact spec_mono (rounds_spec h (by omega) key hk (by omega) hl) fun ⟨_, _⟩ h => Rep.mono h (by omega)
theorem close_spec {Y env D S} (r : Rep rows keys (2 ^ 18) 320 b s.val x) (a : After (Y := Y) rows keys env n D x S) :
    list.circuit.Builder.finish b ⟨s⟩ ⦃ c => Holds c rows keys D x ⦄ := by
  have f := a.flat.2 0 (by omega)
  refine spec_mono (finish_spec r.sim ⟨s⟩ (fun w m => r.lt w (r.wires ▸ m)) (fun _ => a.levels.depth a.wf) ⟨_, f.lt, f.depth⟩)
    fun c h => ?_
  rwa [show nats (⟨s⟩ : alloc.vec.Vec U32).val = x.2 from r.wires] at h
end Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust Vrf.Transparency.Bytes.Gates Build
variable {long : Bool}

theorem circuit_spec (m : keys.Affine) (p : F320ˣ × F320) (h : e320 m.factor = p.1 ∧ e320 m.offset = p.2) :
    rotation.circuit (size long) m ⦃ c => Holds c 640 (2 * keyBits long) 24 (rotation long p) ⦄ := by
  have := VrfRefine.Rotatable.keyBits_range long; have := usize_big
  have a := rotation_at (long := long) p 0 0
  unfold rotation.circuit
  simp only [global_simps, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have : ascon.KeySize.bits (size long) ⦃ r => r.val = keyBits long ⦄ := by cases long <;> simp [size, ascon.KeySize.bits, keyBits]
  step with this as ⟨k, hk⟩
  step as ⟨i, hi⟩; step as ⟨j, hj⟩; step with Build.new_spec as ⟨b, hb⟩; step as ⟨s, hs⟩; step as ⟨i', hi'⟩; step as ⟨v, hv⟩
  rw [hi, hj, hk] at hb
  rw [hi', hk, show 2 * 320 = 640 from rfl] at hv
  have r : Rep 640 (2 * keyBits long) 913 320 b s.val (inputs 640 (2 * keyBits long), .range 320) :=
    ⟨hb.mono (by omega), by rw [hs, List.range_eq_range'], by simpa using congrArg List.length hs, by simp [length_inputs]; omega⟩
  refine spec_bind (Build.encrypt_spec r (by omega) v.deref ((congrArg nats (deref_val v)).trans hv) (by omega)) fun ⟨_, s⟩ r => ?_
  refine spec_bind (scale_spec (s := s.deref) (Rep.deref r) (by omega) _ p.1 h.1) fun ⟨_, _⟩ r => ?_
  refine spec_bind (Build.add_constant_spec r _ (by omega)) fun ⟨_, _⟩ r => ?_
  step as ⟨i, hi⟩; step as ⟨j, hj⟩; step as ⟨v, hv⟩
  rw [hj, hi, hk, show 2 * 320 = 640 from rfl] at hv
  refine spec_bind (Build.encrypt_spec r (by omega) v.deref ((congrArg nats (deref_val v)).trans hv) (by omega)) fun ⟨_, s⟩ r => ?_
  step as ⟨v, hv⟩
  refine spec_bind (Build.add_spec r _ v.deref ((congrArg nats (deref_val v)).trans hv) (by simp) (by omega) (by simp)) fun ⟨b, s⟩ r => ?_
  rw [← num320_e320, h.2] at r
  replace r : Rep 640 (2 * keyBits long) (2 ^ 18) 320 b s.val (Bytes.rotation long p) := by
    rw [Bytes.rotation]; exact Rep.mono r (by simp)
  exact close_spec r a
theorem digest_spec {cap : ℕ} {g : Table cap} [X : Ext] (hX : Computes X g) {c a b top x} (h : Holds c a b top x) :
    list.circuit.Circuit.digest c ⦃ d => dig d = out g (.circuit x.1 x.2) 0 256 ⦄ := by
  have := usize_big
  unfold list.circuit.Circuit.digest list.circuit.Circuit.digest_loop
  refine spec_bind (append_loop _ node (fun i => nodeOf c.nodes.val[i]!) (fun _ => True) _ _ ?_
    fun _ _ _ e => by simp [list.circuit.Circuit.digest_loop.body, e]) fun v ⟨l, e1, e2, _⟩ => ?_
  · intro i it it' v hi e hv
    have hi : i.val < c.nodes.val.length := by simpa using hi
    loop_body list.circuit.Circuit.digest_loop.body e
    step with vec_at as ⟨y, hy⟩
    step as ⟨w, hw⟩
    · simp at hv; scalar_tac
    exact ⟨_, _, rfl, hw, by rw [← hy]; rfl⟩
  · refine spec_mono (hX.circuit _ _) fun d hd => ?_
    rw [hd, deref_val, deref_val, h.outputs, ← h.nodes, e1, with_capacity_val, List.nil_append, e2,
      map_range_of_get (abs := nodeOf) (l := c.nodes.val) (n := c.nodes.len.val) (by simp) fun _ _ => rfl]
end VrfRefine.Rotatable
