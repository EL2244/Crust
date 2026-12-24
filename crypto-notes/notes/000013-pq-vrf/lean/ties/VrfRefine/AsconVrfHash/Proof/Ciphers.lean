import VrfRefine.AsconVrfHash.Statement
import VrfRefine.AsconVrf.Proof.BitsWords
import VrfRefine.Vole.Lists
/-! # The ciphers -/
namespace VrfRefine.AsconVrfHash
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf_hash Vrf.Symmetric.Coded VrfRefine.Primitives VrfRefine.Vole
open Vrf.Math (bit)
open primitives.backend.chosen primitives.backend.chosen.Block.Insts.Vrf_primitivesAesBlock
open vrf_primitives.aes (PARALLEL_BLOCKS)

theorem copy_in (s : Slice U128) (h : s.val.length ≤ 8) :
    round_loop0 ⟨0#usize, s.len⟩ s (Array.repeat 8#usize 0#u128) ⦃ a => ∀ j < s.val.length, a.val[j]! = s.val[j]! ⦄ := by
  unfold round_loop0
  refine spec_mono (fill_loop _ (fun j (y : U128) => y = s.val[j]!) _ _ _ (by simp) (by simpa using h) ?_ ?_)
    fun x hx j hj => hx.1 j (by simp) hj
  · intro i it it' x _ hi e _ _
    unfold round_loop0.body
    simp only [e, bind_tc_ok]
    step with sget as ⟨y, hy⟩
    step as ⟨t, ht⟩
    rw [ht, hy]
  · intro it it' x e
    unfold round_loop0.body
    simp [e]
theorem copy_out (s : Slice U128) (h : s.val.length ≤ 8) (w : Array U128 8#usize) :
    round_loop1 ⟨0#usize, s.len⟩ s w ⦃ t => t.val.length = s.val.length ∧ ∀ j < s.val.length, t.val[j]! = w.val[j]! ⦄ := by
  unfold round_loop1
  refine index_loop _ (fun k (t : Slice U128) => t.val.length = s.val.length ∧ ∀ j < k, t.val[j]! = w.val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' t hi e ⟨h1, h2⟩
    unfold round_loop1.body
    simp only [e, bind_tc_ok]
    step with aget as ⟨y, hy⟩
    step as ⟨u, hu⟩
    refine ⟨_, rfl, by simp [hu, h1], fun j hj => ?_⟩
    have : i.val < t.val.length := by scalar_tac
    by_cases c : j = i.val
    · rw [hu, c, ← hy]; simp_lists
    · rw [hu, ← h2 j (by omega)]; simp_lists
  · intro it it' t e h
    unfold round_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
abbrev Blocks := Block.Insts.Vrf_primitivesAesBlock
theorem rounds : Rounds Blocks U128.bv where
  ofBits x := (spec_ok _).2 rfl
  toBits x := (spec_ok _).2 rfl
  xor a b := by simp [Block.Insts.Vrf_primitivesAesBlock.xor, lift]
  round s k h := by
    show Block.Insts.Vrf_primitivesAesBlock.round s k ⦃ _ ⦄
    unfold Block.Insts.Vrf_primitivesAesBlock.round
    step with copy_in s h as ⟨a, ha⟩
    step as ⟨b, back, hb, hback⟩
    refine spec_bind (portable_rounds.round b k (by simp [hb])) fun c hc => ?_
    obtain ⟨c1, c2⟩ := map_eq_map.1 hc
    rw [hb] at c1 c2
    refine spec_mono (copy_out s h _) fun t ht => map_eq_map.2 ⟨ht.1, fun j hj => ?_⟩
    rw [ht.2 j hj, hback, Array.from_slice_val _ _ (by simpa using c1), c2 j (by simp; omega), ha j hj]
  last s k h := by
    show Block.Insts.Vrf_primitivesAesBlock.last_round s k ⦃ _ ⦄
    unfold Block.Insts.Vrf_primitivesAesBlock.last_round
    refine spec_bind (copy_in s h) fun a ha => ?_
    step as ⟨b, back, hb, hback⟩
    refine spec_bind (portable_rounds.last b k (by simp [hb])) fun c hc => ?_
    obtain ⟨c1, c2⟩ := map_eq_map.1 hc
    rw [hb] at c1 c2
    refine spec_mono (copy_out s h _) fun t ht => map_eq_map.2 ⟨ht.1, fun j hj => ?_⟩
    rw [ht.2 j hj, hback, Array.from_slice_val _ _ (by simpa using c1), c2 j (by simp; omega), ha j hj]

variable {E : BitVec 128 → BitVec 128}
@[step] theorem block_zero : primitives.block.Block.ZERO ⦃ _ => True ⦄ := by simp [primitives.block.Block.ZERO, Block.new]
theorem all128 (c) (h : Keyed U128.bv c E) (x : Slice U128) :
    oracle.encrypt128_all c x ⦃ y => y.val.map (·.bv) = x.val.map fun b => E b.bv ⦄ := by
  have hP : PARALLEL_BLOCKS.val = 8 := by unfold PARALLEL_BLOCKS; rfl
  have hx : x.val.length ≤ Usize.max := x.property
  let I (k : ℕ) (t : Slice U128) := t.val.length = x.val.length ∧
    ∀ j < x.val.length, t.val[j]!.bv = if j < k then E x.val[j]!.bv else x.val[j]!.bv
  unfold oracle.encrypt128_all
  step as ⟨g, hg⟩
  have hg' : g.val = x.val.length / 8 := by simpa [hP] using hg
  have one : oracle.encrypt128_all_loop0 ⟨0#usize, g⟩ c x ⦃ I (8 * g.val) ⦄ := by
    unfold oracle.encrypt128_all_loop0
    refine index_loop _ (fun k => I (8 * k)) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · rintro k it it' t hk e ⟨h1, h2⟩
      unfold oracle.encrypt128_all_loop0.body
      simp only [e, bind_tc_ok]
      step as ⟨i, hi⟩
      step as ⟨z⟩
      step as ⟨a, back, ha, hb⟩
      step as ⟨j, hj⟩
      step as ⟨b, b1, b2⟩
      have : a.length = b.length := by rw [b2]; simp [Slice.length, ha]; omega
      step as ⟨d, hd⟩
      step with encrypt_parallel_spec _ c _ rounds h as ⟨o, ho⟩
      step as ⟨j', hj'⟩
      step as ⟨u, back', u1, u2, u3⟩
      step as ⟨o', ho'⟩
      have : u.length = o'.length := by rw [u2]; simp [Slice.length, ho']; omega
      step as ⟨w, hw⟩
      obtain ⟨-, o2⟩ := map_eq_map.1 ho
      rw [hb, hd, Array.from_slice_val _ _ (by scalar_tac)] at o2
      refine ⟨_, rfl, by simp [u3, h1], fun m hm => ?_⟩
      rw [u3, Slice.setSlice!_val, hw, ho', Array.val_to_slice]
      rw [hP] at hi hj
      by_cases c1 : m < i.val
      · rw [List.getElem!_setSlice!_prefix _ _ _ _ c1, h2 m hm, if_pos (by omega), if_pos (by omega)]
      · by_cases c2 : m < j.val
        · have : b.val[m - i.val]! = t.val[m]! := by
            have q : i.val + (m - i.val) = m := by omega
            rw [b1]; simp_lists [q]
          rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega), o2 _ (by scalar_tac), this, h2 m hm, if_neg (by omega), if_pos (by omega)]
        · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by simp; omega), h2 m hm, if_neg (by omega), if_neg (by omega)]
    · intro it it' t e h
      unfold oracle.encrypt128_all_loop0.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  refine spec_bind one fun t ht => ?_
  step as ⟨a, ha⟩
  rw [hP] at ha
  have h1 := ht.1
  unfold oracle.encrypt128_all_loop1
  refine index_loop _ I _ _ _ _ (by scalar_tac) (ha ▸ ht) ?_ ?_
  · rintro k it it' u hk e ⟨h1, h2⟩
    have : k.val < x.val.length := by scalar_tac
    unfold oracle.encrypt128_all_loop1.body
    simp only [e, bind_tc_ok]
    step with sget as ⟨b, hb⟩
    step with encrypt_spec _ c b rounds h as ⟨b', hb'⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, by simp [hw, h1], fun j hj => ?_⟩
    by_cases o : j = k.val
    · have : w.val[j]! = b' := by rw [hw, o]; simp_lists
      rw [this, hb', hb, h2 _ (by omega), if_neg (by omega), if_pos (by omega), o]
    · have : w.val[j]! = u.val[j]! := by rw [hw]; simp_lists
      rw [this, h2 j hj, if_congr (show j < k.val + 1 ↔ j < k.val by omega) rfl rfl]
  · rintro it it' u e ⟨h1, h2⟩
    unfold oracle.encrypt128_all_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, map_eq_map.2 ⟨h1, fun j hj => by rw [h2 j hj, if_pos (by scalar_tac)]⟩⟩
theorem bit_number (x : Common.Bytes) (k : ℕ) : bit (Rust.number x) k = bitAt x k := by
  induction x generalizing k with
  | nil => simp [Rust.number, bitAt]
  | cons a x ih =>
    rw [number_cons, Nat.add_comm, bit, show 256 * Rust.number x = 2 ^ 8 * Rust.number x from rfl, Nat.testBit_two_pow_mul_add _ a.2]
    by_cases c : k < 8
    · rw [if_pos c, bitAt, Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]; rfl
    · rw [if_neg c, ← bit, ih, bitAt, bitAt, show k / 8 = (k - 8) / 8 + 1 by omega, show k % 8 = (k - 8) % 8 by omega]; rfl
theorem key256 (k : Array U8 32#usize) :
    oracle.aes256 k ⦃ c => Keyed U128.bv c (Faest.aes 256 (.ofNat 256 (Rust.number (bytes k.val)))) ⦄ := by
  unfold oracle.aes256
  simp only [lift, bind_tc_ok, primitives.block.Block.load, Block.new, bind_assoc_eq]
  refine spec_bind (AsconVrf.load_spec _ _ _ (by simp) (by simp)) fun a ha => ?_
  refine spec_bind (AsconVrf.load_spec _ _ _ (by simp) (by simp)) fun b hb => ?_
  refine spec_mono (aes256_spec _ a b rounds) fun c hc => ?_
  have : (b.bv ++ a.bv : BitVec (128 + 128)) = BitVec.ofNat (128 + 128) (Rust.number (bytes k.val)) := vec_ext fun i => by
    rw [BitVec.toNat_ofNat, bit_mod, if_pos i.2, bit_number, BitVec.toNat_append, bit_or, bit_shl]
    have := i.2
    show (if _ then bit b.val _ else 0) + bit a.val _ + (if _ then bit b.val _ else 0) * bit a.val _ = _
    rw [ha, hb]
    by_cases o : i.val < 128
    · rw [if_neg (by omega), if_pos (by simpa using o)]; simp
    · rw [if_pos (by omega), if_pos (by simp; omega), if_neg (by simpa using o)]
      simp [show 128 + (i.val - 128) = i.val by omega]
  exact this ▸ hc
theorem counters (c) (h : Keyed U128.bv c E) (a : U128) :
    oracle.encrypt256_counters c a ⦃ y => y.val.map (·.bv) = (List.range 8).map fun i => E (a.bv ^^^ .ofNat 128 i) ⦄ := by
  simp only [oracle.encrypt256_counters, Block.new, bind_tc_ok]
  exact encrypt_counters_spec _ c a rounds h
theorem stream (c) (h : Keyed U128.bv c E) (a : U128) (n : Usize) :
    oracle.keystream c a n ⦃ y => y.val.map (·.bv) = (List.range n.val).map fun i => E (a.bv ^^^ .ofNat 128 i) ⦄ := by
  unfold oracle.keystream
  step as ⟨z⟩
  refine spec_bind (alloc.vec.from_elem_spec _ z n rfl) fun v hv => ?_
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  refine spec_bind (fill_spec _ c a _ rounds h) fun y hy => (spec_ok _).2 ?_
  rw [← hv.2]; exact hy
theorem ciphers : Ciphers where
  with128 k := spec_mono (aes128_spec _ k rounds) fun c h => ⟨fun x => encrypt_spec _ c x rounds h, all128 c h⟩
  with256 k := spec_mono (key256 k) fun c h => ⟨fun x => encrypt_spec _ c x rounds h, counters c h, fun a n _ => stream c h a n⟩
end VrfRefine.AsconVrfHash
