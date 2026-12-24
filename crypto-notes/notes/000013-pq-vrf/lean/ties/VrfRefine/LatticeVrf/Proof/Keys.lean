import VrfRefine.LatticeVrf.Proof.KeysBase
import VrfRefine.LatticeVrf.Proof.Pack
/-! # Parsing a key -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
theorem le_after (x : Bytes) {a : ℕ} (h : a ≤ x.length) : Vrf.Lattice.le (x.drop a) = Vrf.Lattice.le x / 2 ^ (8 * a) := by
  have := le_lt (x.take a)
  conv_rhs => rw [← List.take_append_drop a x, le_append]
  rw [List.length_take, min_eq_left h, pow_256] at *
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt this, zero_add]
theorem read_layer_spec (b : Slice U8) (hb : b.val.length = 323328) (off i : Usize) (hi : i.val < 7) (ho : off.val = cat1.offset i.val) :
    keys.read_layer b off i ⦃ t ok => t.val.length = rowsOf i.val ∧ (∀ k < 256 * rowsOf i.val, co t.val k = readT cat1 (bytes b.val) i.val k) ∧
      (ok = true ↔ ∀ k < 256 * rowsOf i.val, readT cat1 (bytes b.val) i.val k < modOf i.val) ⦄ := by
  obtain ⟨r1, -, -, -, -, b0, b1, -, o⟩ := sizes _ hi
  rw [Params.offset_succ hi, ← ho] at o
  unfold keys.read_layer keys.read_layer_loop
  simp only [ring.DEGREE]
  step with shapes_spec as ⟨sh, h1, _, h3, h4⟩
  step with fresh_spec (inst := core.clone.CloneI64) (fun _ => rfl) as ⟨t, lt, _⟩
  step as ⟨n, hn⟩
  change off.val + 32 * rowsOf i.val * bits (modOf i.val) ≤ _ at o
  rw [← h4] at o b0 b1
  refine index_loop _ (fun j (x : alloc.vec.Vec Res × Bool) => x.1.val.length = rowsOf i.val ∧
    (∀ k < j, co x.1.val k = readT cat1 (bytes b.val) i.val k) ∧ (x.2 = true ↔ ∀ k < j, readT cat1 (bytes b.val) i.val k < modOf i.val))
    _ _ _ _ (Nat.zero_le _) ⟨lt.trans h1, by simp, by simp⟩ ?_ ?_
  · rintro k it it' ⟨t, ok⟩ hk en ⟨lt, ht, hok⟩
    dsimp only at lt ht hok
    unfold keys.read_layer_loop.body
    simp only [en, bind_tc_ok, ring.DEGREE]
    have : (k.val + 1) * sh.bits.val ≤ 256 * rowsOf i.val * sh.bits.val := Nat.mul_le_mul_right _ (by omega)
    have : 8 * off.val + k.val * sh.bits.val + sh.bits.val ≤ 8 * 323328 := by linarith
    step as ⟨i2, h2⟩
    step as ⟨i3, h3'⟩
    step as ⟨i4, h4'⟩
    step as ⟨x, hx⟩
    have hx : x.val = readT cat1 (bytes b.val) i.val k.val := by
      rw [hx, readT, unpack, ← ho, le_after _ (by rw [bytes_length]; omega), Nat.div_div_eq_div_mul, ← pow_add, h4', h2, h3', h4, mul_comm k.val]
    step as ⟨j, hj⟩
    step as ⟨a, back, ha, hback⟩
    step as ⟨u, hu⟩
    step as ⟨a', ha'⟩
    refine ⟨_, rfl, by simpa [hback] using lt, fun m hm => ?_, ?_⟩
    · simp only [hback, ha', ha, alloc.vec.Vec.set_val_eq, ← getElem!_pos]
      rw [co_set _ k.val (by omega) j u hj hu]
      split_ifs with c
      · rw [c, hx]
      · exact ht m (by omega)
    · simp only [Bool.and_eq_true, hok, decide_eq_true_eq, IScalar.lt_equiv, hx, h3, Nat.forall_lt_succ_right]
  · rintro it it' ⟨t, ok⟩ en h
    unfold keys.read_layer_loop.body
    simp only [en, bind_tc_ok]
    rw [hn, h1, mul_comm] at h
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩
variable [X : Ext] [D : Cache] {g : Oracle} (V : Views X g)
theorem from_bytes_spec (hD : Cached X D) (pk : Slice U8) : keys.PublicKey.from_bytes pk ⦃ r => match r with
    | .Ok k => KeyOk cat1 (bytes pk.val) ∧ IsKey V k (.read cat1 (sharedOf g) (bytes pk.val))
        (.read cat1 (g (xofIn cat1 2 ((bytes pk.val).take (cat1.offset 6)))) (bytes pk.val)) (bytes pk.val)
    | .Err e => ¬ KeyOk cat1 (bytes pk.val) ∧ e = if pk.val.length = 323328 then .KeyRange else .KeyLength ⦄ := by
  have o7 : cat1.offset 7 = 323328 := by decide +kernel
  have o6 : cat1.offset 6 = 311040 := by decide +kernel
  unfold keys.PublicKey.from_bytes keys.PublicKey.from_bytes_loop
  simp only [params.PUBLIC_KEY_BYTES]
  split
  · have c : ¬ pk.val.length = 323328 := by scalar_tac
    exact (WP.spec_ok _).2 ⟨fun h => c (by rw [← o7, ← h.1, bytes_length]), (if_neg c).symm⟩
  have c : pk.val.length = 323328 := by scalar_tac
  refine span_loop stepsSize _ (fun i (x : alloc.vec.Vec ring.Matrix × Usize) => x.2.val = cat1.offset i ∧ x.1.val.length = i ∧
    ∀ j < i, IsMatrix x.1.val[j]! (rowsOf j) 1 (flat (readT cat1 (bytes pk.val) j) 1) ∧
      ∀ k < 256 * rowsOf j, readT cat1 (bytes pk.val) j k < modOf j) _ _ _ _ ⟨rfl, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨t, off⟩ - hi en ⟨ho, lt, ht⟩
    have hi : i.val < 7 := hi
    dsimp only at ho lt ht
    obtain ⟨r1, -, -, -, q1, -, b1, -, o⟩ := sizes _ hi
    unfold keys.PublicKey.from_bytes_loop.body
    simp only [en, bind_tc_ok, ring.DEGREE]
    step with read_layer_spec pk c off i hi ho as ⟨l, ok, ll, hl, hok⟩
    split
    swap
    · exact (WP.spec_ok _).2 (.inr ⟨_, rfl, fun h => ‹¬ ok = true› (hok.2 (h.2 _ hi)), rfl⟩)
    have hr := hok.1 ‹_›
    step with matrix_flat l.deref 1#usize (rowsOf i.val) (readT cat1 (bytes pk.val) i.val) (by simp) (by simp) r1 (by simpa using ll) q1
      (within_iff.2 fun k hk => by
        rw [deref_val, ll] at hk; rw [deref_val, hl k hk]; exact ⟨Int.natCast_nonneg _, Int.le_sub_one_of_lt (hr k hk)⟩)
      (by simpa [ll] using hl) as ⟨m, hm⟩
    step as ⟨t', ht'⟩
    step with shapes_spec as ⟨sh, h1⟩
    step as ⟨w, hw⟩
    have hw : w.val = 32 := hw
    step as ⟨i1, e1⟩
    step with shapes_spec as ⟨sh', _, _, _, h4⟩
    rw [Params.offset_succ hi, ← ho] at o
    change off.val + 32 * rowsOf i.val * bits (modOf i.val) ≤ _ at o
    rw [hw, h1, mul_comm] at e1
    rw [← e1, ← h4] at o
    step as ⟨i2, e2⟩
    step as ⟨off', e3⟩
    refine .inl ⟨_, rfl, by rw [Params.offset_succ hi, e3, e2, e1, h4, ho], by simp [ht', lt], fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [ht', List.getElem!_append_left _ _ _ (by omega)]; exact ht j hj
    · rw [ht', List.getElem!_append_right _ _ _ (by omega), lt, Nat.sub_self]; exact ⟨hm, hr⟩
  · rintro it it' ⟨t, off⟩ en ⟨-, lt, ht⟩
    unfold keys.PublicKey.from_bytes_loop.body
    simp only [en, bind_tc_ok, params.HEAD_BYTES, hash.KeyHash.new]
    step as ⟨s, hs⟩
    step with binding_spec V as ⟨m, hm⟩
    step as ⟨v, hv⟩
    step with V.keyHash _ as ⟨h, hh⟩
    have ok : KeyOk cat1 (bytes pk.val) := ⟨by rw [o7, bytes_length, c], fun j hj => (ht j hj).2⟩
    rw [show bytes s.val = (bytes pk.val).take (cat1.offset 6) by rw [hs, o6, ← bytes_take]; rfl] at hm
    exact ⟨_, rfl, ok, Stored.isKey V hD ⟨lt, fun j hj => (ht j hj).1, hm⟩ ok (congrArg bytes hv) hh⟩
end VrfRefine.LatticeVrf
