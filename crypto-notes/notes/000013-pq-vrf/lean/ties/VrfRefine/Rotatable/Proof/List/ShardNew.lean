import VrfRefine.Rotatable.Proof.List.Verifier
import VrfRefine.Rotatable.Proof.List.ShardModel
import VrfRefine.Rotatable.Proof.Circuit
/-! # The shard as a relation -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset Function
open Rust hiding le
set_option exponentiation.threshold 400
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At

variable {cap : ℕ} {g : Table cap} {long : Bool}
theorem shape_spec (n : Usize) (hn : n.val ≤ 20) : rotation.shape (size long) n
    ⦃ s => s.witness_bits.val = 2 * stringBits long ∧ s.pads.val = 24 * (2 * n.val + 21) ⦄ := by
  have := keyBits_le long
  simp only [rotation.shape, list.messages_per_layer, global_simps]
  step with VrfRefine.Rotatable.witness_bits_spec as ⟨a, ha⟩
  rw [stringBits] at ha ⊢
  step as ⟨b, hb⟩; step as ⟨c, hc⟩; step as ⟨d, hd⟩; step as ⟨e, he⟩
  rw [show Nat.clog 2 320 = 9 by decide] at he
  step*
  exact ⟨by omega, by rw [i4_post, hc]; omega⟩
variable (g long) in
/-- The rotation between the odd key o and the even key v. -/
structure IsRotation (r : rotation.Rotation) (o v : Pub) : Prop where
  (odd : IsPub g long r.odd o) (even : IsPub g long r.even v)
  circuit : Holds r.circuit 640 (2 * keyBits long) 24 (rotation long (remask o v))
  digest : dig r.circuit_digest = out g (.circuit (rotation long (remask o v)).1 (rotation long (remask o v)).2) 0 256
variable (g long) in
structure IsShard {e : ℕ} (x : rotation.Shard) (s : Shard e) (t : ℕ → ℕ → F2) : Prop where
  (rot : IsRotation g long x.rotation s.odd s.even) (rows : Sliced x.rows e 640 t)
  table : ∀ i : Fin _, ∀ j < 640, t i.val j = rowBits (s.rows i) (rowName j)
  digest : dig x.rows_digest = out g (.rows ((List.ofFn s.rows).flatMap fun y => le 40 (num320 y.1) ++ le 40 (num320 y.2))) 0 256
variable [X : Ext] (hX : Computes X g)
include hX in
theorem rotation_new_spec {old new p p'} (h : IsPub g long old p) (h' : IsPub g long new p') : rotation.Rotation.new old new
    ⦃ r => (opt r).elim (p.odd = p'.odd) fun x => p.odd ≠ p'.odd ∧ x.old_parity = parity p.odd ∧
      IsRotation g long x (if p.odd then p else p') (if p.odd then p' else p) ⦄ := by
  simp only [rotation.Rotation.new, keys.PublicKey.key_size, keys.PublicKey.copied, h.size, h'.size, bind_tc_ok]
  step with VrfRefine.Rotatable.key_bits_spec as ⟨a, ha⟩; step with VrfRefine.Rotatable.key_bits_spec as ⟨b, hb⟩
  rw [if_neg (by simp [UScalar.eq_equiv, ha, hb])]
  step with parity_spec h as ⟨q, hq⟩; step with parity_spec h' as ⟨q', hq'⟩
  subst hq hq'
  cases e : p.odd <;> cases e' : p'.odd <;> simp only [parity, if_true, if_false, Bool.false_eq_true, spec_ok, opt, Option.elim_none]
  · refine spec_bind (between_spec h' h) fun m hm => spec_bind (circuit_spec m _ hm) fun c hc => spec_bind (parity_spec h) fun q hq =>
      spec_bind (digest_spec hX hc) fun d hd => (spec_ok _).2 ⟨by simp, by simp [hq, e, parity], h', h, hc, hd⟩
  · refine spec_bind (between_spec h h') fun m hm => spec_bind (circuit_spec m _ hm) fun c hc => spec_bind (parity_spec h) fun q hq =>
      spec_bind (digest_spec hX hc) fun d hd => (spec_ok _).2 ⟨by simp, by simp [hq, e, parity], h, h', hc, hd⟩
omit X in
theorem le_join (a b : ℕ) (ha : a < 2 ^ 320) : le 80 (a + 2 ^ 320 * b) = le 40 a ++ le 40 b := by
  simp only [le]
  rw [show List.range 80 = List.range (40 + 40) from rfl, List.range_add, List.map_append, List.map_map]
  refine congrArg₂ _ (List.map_congr_left fun i hi => Fin.ext ?_) (List.map_congr_left fun i hi => ?_)
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (List.mem_range.1 hi)
    simp only [Fin.val_ofNat]
    rw [show 2 ^ 320 * b = 256 ^ i * (256 * (256 ^ k * b)) by
      rw [show (2 : ℕ) ^ 320 = 256 ^ (i + k + 1) by rw [← hk]; norm_num]; ring, Nat.add_mul_div_left _ _ (by positivity),
      Nat.add_mul_mod_self_left]
  · simp only [comp, pow_add]
    rw [← Nat.div_div_eq_div_mul, show (256 : ℕ) ^ 40 = 2 ^ 320 by norm_num, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt ha, zero_add]
omit X in
theorem num_join (a b : Array U64 5#usize) : num [a.val[0]!, a.val[1]!, a.val[2]!, a.val[3]!, a.val[4]!, b.val[0]!, b.val[1]!, b.val[2]!,
    b.val[3]!, b.val[4]!] = num a.val + 2 ^ 320 * num b.val := by
  have five (a : Array U64 5#usize) : a.val = [a.val[0]!, a.val[1]!, a.val[2]!, a.val[3]!, a.val[4]!] := by
    have h : a.val.length = 5 := by simp
    generalize a.val = l at h
    match l, h with | [_, _, _, _, _], _ => rfl
  conv_rhs => rw [five a, five b]
  simp only [num, nats, List.map, Nat.ofDigits, Nat.cast_id]; ring
theorem pairs_spec (y y' : Slice keys.Label) (h : y.val.length = y'.val.length) (v) (hv : v.val = []) :
    rotation.Shard.new_loop1 ⟨0#usize, y.len⟩ y y' v ⦃ r => r.val.map (num ·.val) =
      (List.range y.val.length).map fun i => num320 (y.val.map lab)[i]! + 2 ^ 320 * num320 (y'.val.map lab)[i]! ⦄ := by
  refine spec_mono (append_loop _ (num ·.val) (fun i => num320 (y.val.map lab)[i]! + 2 ^ 320 * num320 (y'.val.map lab)[i]!)
    (fun _ => True) _ _ ?_ ?_) fun r ⟨l, e, h, _⟩ => by simpa [e, hv] using h
  · intro i it it' x hi e hl
    have hi : i.val < y.val.length := by simpa using hi
    have := y.property
    loop_body rotation.Shard.new_loop1.body e
    step as ⟨a, ha⟩; step as ⟨u, hu, _⟩; step as ⟨b, hb⟩; step as ⟨w, hw, _⟩
    iterate 10 step
    step as ⟨r, hr⟩
    refine ⟨_, _, rfl, hr, ?_⟩
    rw [map_at _ hi, map_at _ (h ▸ hi), ← ha, ← hb, ← hu, ← hw, num320_e320, num320_e320, ← num_join]
    simp only [Array.make, Array.from_val, *]
  · intro it it' x e
    loop_body rotation.Shard.new_loop1.body e
    exact (spec_ok _).2 rfl
omit X in
theorem log_spec (y : Slice keys.Label) : rotation.Shard.new_loop0 y 15#usize
    ⦃ n => 15 ≤ n.val ∧ n.val ≤ 20 ∧ ∀ m, 15 ≤ m → m ≤ 20 → y.val.length = 2 ^ m → n.val = m ⦄ := by
  refine loop.spec_decr_nat (fun c => 20 - c.val) (fun c => 15 ≤ c.val ∧ c.val ≤ 20 ∧ ∀ m, 15 ≤ m → m < c.val → y.val.length ≠ 2 ^ m)
    _ _ _ ?_ ⟨by simp, by simp, fun m a b => by simp at b; omega⟩
  rintro c ⟨h1, h2, h3⟩
  simp only [rotation.Shard.new_loop0.body, global_simps]
  split_ifs with k
  · step as ⟨i, hi⟩
    split_ifs with k'
    · step as ⟨j, hj⟩
      refine ⟨by omega, by scalar_tac, fun m a b e => ?_, by scalar_tac⟩
      by_cases c' : m = c.val
      · subst c'; simp [UScalar.eq_equiv, hi, e] at k'
      · exact h3 m a (by omega) e
    · refine (spec_ok _).2 ⟨h1, h2, fun m _ _ e => ?_⟩
      simp [UScalar.eq_equiv, hi, e] at k'; exact k'
  · refine (spec_ok _).2 ⟨h1, h2, fun m a b e => ?_⟩
    by_contra n; exact h3 m a (by scalar_tac) e
/-- The lengths fit a shard. -/
def Fit (y y' : List F320) : Prop := y.length.log2 - 15 ≤ 5 ∧ y.length = 2 ^ (15 + (y.length.log2 - 15)) ∧ y'.length = y.length
include hX in
theorem shard_new_spec {r : rotation.Rotation} {p p' : Pub} (hp : r.old_parity = parity p.odd)
    (hr : IsRotation g long r (if p.odd then p else p') (if p.odd then p' else p)) (y y' : Slice keys.Label) :
    rotation.Shard.new r y y' ⦃ x => (opt x).elim (¬ Fit (y.val.map lab) (y'.val.map lab)) fun x => Fit (y.val.map lab) (y'.val.map lab) ∧
      x.rotation = r ∧ ∀ e, e = (y.val.map lab).length.log2 - 15 → ∃ t, IsShard g long x (rotate p p' (e := e) (fun i => (y.val.map lab)[i.val]!)
        fun i => (y'.val.map lab)[i.val]!) t ⦄ := by
  simp only [rotation.Shard.new, global_simps, Fit, List.length_map]
  step with log_spec as ⟨n, n1, n2, n3⟩; step as ⟨i, hi⟩
  split_ifs with k k'
  · exact (spec_ok _).2 fun ⟨a, b, _⟩ => by
      rw [n3 _ (by omega) (by omega) b, ← b] at hi
      exact bne_iff_ne.1 k (UScalar.eq_of_val_eq (hi.trans (Slice.len_val y).symm))
  · exact (spec_ok _).2 fun ⟨_, _, c⟩ => bne_iff_ne.1 k' (UScalar.eq_of_val_eq ((Slice.len_val y).trans (c.symm.trans (Slice.len_val y').symm)))
  have k : y.val.length = 2 ^ n.val := by symm; simpa [UScalar.eq_equiv, hi] using k
  have k' : y.val.length = y'.val.length := by simpa [UScalar.eq_equiv] using k'
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le n1
  have lg : y.val.length.log2 - 15 = e := by rw [k, Nat.log2_two_pow]; omega
  rw [lg]
  have go (u w : Slice keys.Label) (hu : u.val.length = 2 ^ (15 + e)) (hw : u.val.length = w.val.length) (q) (hq : q = r.old_parity)
      (s : Shard e) (hs : IsRotation g long r s.odd s.even) (hr : ∀ i, s.rows i = ((u.val.map lab)[i.val]!, (w.val.map lab)[i.val]!)) :
      (do let rows ← rotation.Shard.new_loop1 ⟨0#usize, u.len⟩ u w (alloc.vec.Vec.with_capacity _ u.len)
          let R ← list.rows.Rows.new n rows.deref
          let a ← hash.rows rows.deref
          ok (core.result.Result.Ok (E := error.Error) (⟨{ r with old_parity := q }, R, a⟩ : rotation.Shard)))
        ⦃ x => (opt x).elim False fun x => x.rotation = r ∧ ∃ t, IsShard g long x s t ⦄ := by
    subst hq
    refine spec_bind (pairs_spec u w hw _ rfl) fun v hv => ?_
    obtain ⟨lv, gv⟩ := map_range_get hv
    refine spec_bind (rows_new_spec n _ he (by omega) (by simp [lv, hu])) fun R hR => spec_bind (hX.rows _) fun a ha =>
      (spec_ok _).2 ⟨rfl, _, hs, hR, fun i j hj => ?_, ?_⟩
    · rw [deref_val, gv i (i.2.trans_eq hu.symm), hr, rowBits, Bytes.bits, rowName, Fin.val_ofNat, Nat.mod_eq_of_lt hj]
    · rw [ha, deref_val, show v.val.flatMap (fun r => le 80 (num r.val)) = (v.val.map (num ·.val)).flatMap (le 80) by
        rw [List.flatMap_map], hv, hu, List.flatMap_map, List.ofFn_eq_map, List.flatMap_map, ← List.map_coe_finRange_eq_range, List.flatMap_map]
      refine congrArg (fun f => out g (.rows (List.flatMap f _)) 0 256) (funext fun i => ?_)
      rw [hr, le_join _ _ (Vrf.Transparency.Bytes.num320_lt_pow _)]
  rw [he] at k
  cases e' : p.odd <;> simp only [hp, e', parity, if_true, if_false, Bool.false_eq_true, bind_tc_ok, rotate] at hr ⊢
  · exact spec_mono (go y' y (k' ▸ k) k'.symm _ (by simp [hp, e', parity]) ⟨_, _, _⟩ hr fun _ => rfl) fun x hx => by
      cases x
      exacts [⟨by omega, k, k'.symm, hx.1, fun _ e => e ▸ hx.2⟩, hx.elim]
  · exact spec_mono (go y y' k k' _ (by simp [hp, e', parity]) ⟨_, _, _⟩ hr fun _ => rfl) fun x hx => by
      cases x
      exacts [⟨by omega, k, k'.symm, hx.1, fun _ e => e ▸ hx.2⟩, hx.elim]
end VrfRefine.Rotatable
