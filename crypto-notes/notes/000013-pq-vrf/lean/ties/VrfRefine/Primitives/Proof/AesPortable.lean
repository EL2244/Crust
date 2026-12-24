import VrfRefine.Primitives.Proof.AesSub
import VrfRefine.Primitives.Proof.AesLinear
/-! # The portable rounds obey the laws -/
namespace VrfRefine.Primitives.AesProof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust vrf_primitives
open Faest (sbox)

/-- y is x after SubBytes. -/
def Subbed (x y : U128) : Prop := ∀ k < 16, bt y.bv k = sbox (bt x.bv k)
theorem sub_blocks_spec (s : Slice U128) (h : s.val.length ≤ 8) :
    aes.sub_blocks s ⦃ t => t.val.length = s.val.length ∧ ∀ j < s.val.length, Subbed s.val[j]! t.val[j]! ⦄ := by
  have load : aes.sub_blocks_loop0 ⟨0#usize, s.len⟩ s (Array.repeat 8#usize 0#u128) ⦃ a =>
      Wrote id (s.val[·]!) (Array.repeat 8#usize 0#u128).val s.val.length a.val ⦄ := by
    unfold aes.sub_blocks_loop0
    refine index_loop _ (fun k a => Wrote id (s.val[·]!) (Array.repeat 8#usize 0#u128).val k a.val) _ _ _ _ (by simp) .zero ?_ ?_
    · intro i it it' a hi e hw
      unfold aes.sub_blocks_loop0.body
      simp only [e, bind_tc_ok]
      step as ⟨t, ht⟩
      step as ⟨b, hb⟩
      refine ⟨_, rfl, ?_⟩
      rw [hb, Array.set_val_eq]
      exact hw.succ (by rw [ht, getElem!_pos]; rfl)
    · intro it it' a e hw
      unfold aes.sub_blocks_loop0.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hw⟩
  unfold aes.sub_blocks aes.PARALLEL_BLOCKS
  step
  step with load as ⟨a, ha⟩
  step with sub_bytes_spec as ⟨b, hb⟩
  unfold aes.sub_blocks_loop1
  refine index_loop _ (fun k t => Wrote id (b.val[·]!) s.val k t.val) _ _ _ _ (by simp) .zero ?_ ?_
  · intro i it it' t hi e hw
    have := hw.1
    unfold aes.sub_blocks_loop1.body
    simp only [e, bind_tc_ok]
    step as ⟨v, hv⟩
    step as ⟨t', ht⟩
    refine ⟨_, rfl, ?_⟩
    rw [ht, Slice.set_val_eq]
    exact hw.succ (by rw [hv, getElem!_pos]; rfl)
  · intro it it' t e hw
    unfold aes.sub_blocks_loop1.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hw.1, fun j hj k hk => ?_⟩
    have e1 : t.val[j]! = b.val[j]! := by rw [getElem!_pos _ _ (hw.1 ▸ hj)]; exact hw.2.1 j _ hj
    have e2 : a.val[j]! = s.val[j]! := by rw [getElem!_pos a.val _ (by simp; omega)]; exact ha.2.1 j _ hj
    rw [e1, hb j (by omega) k hk, e2]

theorem src_lt (j : ℕ) : src j < 16 := by unfold src; omega
theorem map_of_wrote {s t u : List U128} {f : U128 → BitVec 128} (h : t.length = s.length)
    (hw : Wrote U128.bv (fun j => f s[j]!) t t.length u) : u.map U128.bv = s.map f := by
  rw [hw.all, h, ← map_range s f default]
  simp only [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]

theorem last_round_spec (s : Slice U128) (key : U128) (h : s.val.length ≤ 8) :
    U128.Insts.Vrf_primitivesAesBlock.last_round s key ⦃ t => t.val.map U128.bv = s.val.map fun b => aesLast b.bv key.bv ⦄ := by
  unfold U128.Insts.Vrf_primitivesAesBlock.last_round
  step with sub_blocks_spec as ⟨t, hl, ht⟩
  unfold U128.Insts.Vrf_primitivesAesBlock.last_round_loop
  refine index_loop _ (fun k u => Wrote U128.bv (fun j => aesLast (s.val[j]!).bv key.bv) t.val k u.val) _ _ _ _ (by simp) .zero ?_ ?_
  · intro i it it' u hi e hw
    have := hw.1
    unfold U128.Insts.Vrf_primitivesAesBlock.last_round_loop.body
    simp only [e, bind_tc_ok, lift]
    step as ⟨v, hv⟩
    step with shift_rows_spec as ⟨v1, h1⟩
    step as ⟨u', hu⟩
    refine ⟨_, rfl, ?_⟩
    rw [hu, Slice.set_val_eq]
    refine hw.succ (bt_ext fun j hj => ?_)
    rw [xor_bv, bt_xor, h1 _ hj, hv, hw.read, ← getElem!_pos, ht _ (by scalar_tac) _ (src_lt _), bt_aesLast _ _ hj]
  · intro it it' u e hw
    unfold U128.Insts.Vrf_primitivesAesBlock.last_round_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, map_of_wrote (f := fun b => aesLast b.bv key.bv) hl hw⟩

theorem round_spec (s : Slice U128) (key : U128) (h : s.val.length ≤ 8) :
    U128.Insts.Vrf_primitivesAesBlock.round s key ⦃ t => t.val.map U128.bv = s.val.map fun b => aesRound b.bv key.bv ⦄ := by
  unfold U128.Insts.Vrf_primitivesAesBlock.round
  step with sub_blocks_spec as ⟨t, hl, ht⟩
  unfold U128.Insts.Vrf_primitivesAesBlock.round_loop
  refine index_loop _ (fun k u => Wrote U128.bv (fun j => aesRound (s.val[j]!).bv key.bv) t.val k u.val) _ _ _ _ (by simp) .zero ?_ ?_
  · intro i it it' u hi e hw
    have := hw.1
    unfold U128.Insts.Vrf_primitivesAesBlock.round_loop.body
    simp only [e, bind_tc_ok, lift]
    step as ⟨v, hv⟩
    step with shift_rows_spec as ⟨v1, h1⟩
    step with mix_columns_spec as ⟨v2, h2⟩
    step as ⟨u', hu⟩
    refine ⟨_, rfl, ?_⟩
    rw [hu, Slice.set_val_eq]
    refine hw.succ (bt_ext fun j hj => ?_)
    have e (r) : bt v1.bv (below j r) = sbox (bt (s.val[i.val]!).bv (src (below j r))) := by
      rw [h1 _ (by unfold below; omega), hv, hw.read, ← getElem!_pos, ht _ (by scalar_tac) _ (src_lt _)]
    rw [xor_bv, bt_xor, h2 _ hj, e, e, e, e, bt_aesRound _ _ hj]
  · intro it it' u e hw
    unfold U128.Insts.Vrf_primitivesAesBlock.round_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, map_of_wrote (f := fun b => aesRound b.bv key.bv) hl hw⟩

theorem portable : Rounds U128.Insts.Vrf_primitivesAesBlock U128.bv :=
  ⟨fun _ => (spec_ok _).2 rfl, fun _ => (spec_ok _).2 rfl, fun _ _ => (spec_ok _).2 rfl, round_spec, last_round_spec⟩
end VrfRefine.Primitives.AesProof
