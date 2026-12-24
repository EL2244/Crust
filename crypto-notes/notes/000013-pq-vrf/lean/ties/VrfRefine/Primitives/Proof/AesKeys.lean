import VrfRefine.Primitives.Proof.AesCipher
import VrfRefine.Primitives.Proof.AesSchedule
/-! # The key schedule over any lawful rounds -/
namespace VrfRefine.Primitives.AesProof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust vrf_primitives
open Faest (bytesOf)
variable {B : Type} {I : aes.Block B} {bits : B → BitVec 128}

theorem sub_word_spec (hI : Rounds I bits) (w : U32) : aes.sub_word I w ⦃ r => r.bv = subW w.bv ⦄ := by
  unfold aes.sub_word
  simp only [lift, bind_tc_ok]
  step as ⟨i1, _, h1⟩
  step as ⟨i3, _, h3⟩
  step with Rounds.ofBits hI as ⟨t, ht⟩
  have e : bits t = copies w.bv := by
    simp only [ht, or_bv, h3, h1, widen_bv, copies]
  simp only [Array.to_slice_mut]
  step with Rounds.ofBits hI as ⟨t1, ht1⟩
  step with Rounds.last hI as ⟨s1, hs1⟩
  have hl : s1.val.length = 1 := by simpa using congrArg List.length hs1
  step as ⟨t2, ht2⟩
  step with Rounds.toBits hI as ⟨i5, h5⟩
  rw [narrow_bv, h5, ht2, ← getD_map _ bits 0, Array.from_slice_val _ _ hl, hs1, subW, ← e, ht1]
  simp

theorem rc_eq : ∀ j < 10, U32.bv (aes.ROUND_CONSTANTS.val[j]!) = rc j := by
  unfold aes.ROUND_CONSTANTS; decide +kernel

theorem copy_spec {n m : Usize} (key : Array B n) (z : B) (h : n.val ≤ m.val) :
    aes.expand_loop0 ⟨0#usize, n⟩ key (Array.repeat m z) ⦃ y => (y.val.map bits).take n.val = key.val.map bits ⦄ := by
  unfold aes.expand_loop0
  refine index_loop _ (fun k s => Wrote bits (fun j => (key.val.map bits).getD j 0) (Array.repeat m z).val k s.val)
    _ _ _ _ (by simp) .zero ?_ ?_
  · intro i it it' y hi e h
    unfold aes.expand_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨t, ht⟩
    step as ⟨a, ha⟩
    refine ⟨_, rfl, ?_⟩
    rw [ha, Array.set_val_eq]
    exact h.succ (by rw [ht, getD_map])
  · intro it it' y e hw
    unfold aes.expand_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp; omega) fun j h1 h2 => ?_⟩
    rw [List.getElem_take, List.getElem_map, hw.2.1 j _ (by simpa using h2), ← List.getD_eq_getElem _ 0]

theorem expand_spec (hI : Rounds I bits) {n : Usize} (m : Usize) (key : Array B n)
    (h : n.val = 1 ∧ m.val = 11 ∨ n.val = 2 ∧ m.val = 15) :
    aes.expand m I key ⦃ c => c.val.map bits = schedule n.val (key.val.map bits) (m.val - n.val) ⦄ := by
  unfold aes.expand
  step with Rounds.ofBits hI as ⟨z, _⟩
  step with copy_spec (bits := bits) key z (m := m) (by omega) as ⟨y, hy⟩
  unfold aes.expand_loop1
  refine spec_bind' ?_ fun _ => (spec_ok _).2
  refine index_loop _ (fun k (s : Array B m) => n.val ≤ k ∧ (s.val.map bits).take k = schedule n.val (key.val.map bits) (k - n.val))
    _ _ _ _ (show n.val ≤ m.val by omega) ⟨le_rfl, by rw [hy, Nat.sub_self]; rfl⟩ ?_ ?_
  · rintro i it it' y hi e ⟨h0, hk⟩
    have rd (j) (hj : j < i.val) (h' : j < y.val.length) :
        bits y.val[j] = (schedule n.val (key.val.map bits) (i.val - n.val)).getD j 0 := by
      rw [← hk, ← getD_map _ bits 0]; simp [List.getD_eq_getElem?_getD, hj]
    have hn : 1 ≤ n.val := by omega
    unfold aes.expand_loop1.body
    simp only [e, bind_tc_ok, lift]
    step as ⟨i1, h1⟩
    step as ⟨t, ht⟩
    step with Rounds.toBits hI as ⟨i2, h2⟩
    step as ⟨i3, _, h3⟩
    step with sub_word_spec hI as ⟨w, hw⟩
    step as ⟨i5, h5⟩
    have : (if i5 = 0#usize then do
        let i7 ← i / n
        let i8 ← i7 - 1#usize
        let i9 ← Array.index_usize aes.ROUND_CONSTANTS i8
        ok (core.num.U32.rotate_right w 8#u32 ^^^ i9) else ok w) ⦃ w' =>
        w'.bv = first n.val (schedule n.val (key.val.map bits) (i.val - n.val)) i.val ⦄ := by
      have ew : w.bv = subW (((schedule n.val (key.val.map bits) (i.val - n.val)).getD (i.val - 1) 0 >>> 96).setWidth 32) := by
        rw [hw, ← h1, ← rd _ (by omega) (by simp; omega), ← ht, ← h2]
        simp only [narrow_bv, h3]
      have hd : 1 ≤ i.val / n.val ∧ i.val / n.val ≤ 10 := by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h0 ⊢ <;> omega
      rw [first, ← ew, ← h5]
      split_ifs with c0 c1 c1
      · step as ⟨i7, h7⟩
        step as ⟨i8, h8⟩
        step as ⟨i9, h9⟩
        rw [← h7, ← h8, ← rc_eq _ (by omega), getElem!_pos _ _ (by simp; omega), ← h9]; rfl
      · exact absurd (by rw [c0]; rfl) c1
      · exact absurd (by scalar_tac) c0
      · exact (spec_ok _).2 rfl
    step with this as ⟨w', hw'⟩
    step as ⟨i6, h6⟩
    step as ⟨t1, ht1⟩
    step with Rounds.toBits hI as ⟨i7, h7⟩
    step as ⟨i9, _, h9⟩
    step as ⟨i10, _, h10⟩
    step with Rounds.ofBits hI as ⟨t2, ht2⟩
    step as ⟨a, ha⟩
    refine ⟨_, rfl, by omega, ?_⟩
    have e2 : bits t2 = spread (bits t1) w'.bv := by
      simp only [ht2, xor_bv, h10, h9, h7, widen_bv, spread]
    rw [ha, Array.set_val_eq, List.map_set, List.take_add_one, List.take_set_of_le le_rfl, hk,
      List.getElem?_set_self (by simp; omega), show i.val + 1 - n.val = i.val - n.val + 1 by omega, schedule,
      show n.val + (i.val - n.val) = i.val by omega, ← hw', e2, ht1, rd _ (by omega), h6]
    rfl
  · rintro it it' y e ⟨-, hk⟩
    unfold aes.expand_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [← hk, List.take_of_length_le (by simp)]⟩

theorem key128_spec (hI : Rounds I bits) (k : B) : aes.aes128 I k ⦃ c => Keyed bits c (Faest.aes 128 (bits k)) ⦄ := by
  unfold aes.aes128
  step with expand_spec hI as ⟨c, hc⟩
  refine keyed_iff.2 ⟨by simp, funext fun x => ?_⟩
  have := keyExpansion_eq (n := 1) (.inl rfl) [bits k] rfl 10
  rw [hc, Faest.aes_eq_encrypt (by decide), show bytesOf (bits k) = flat [bits k] by simp [flat]]
  exact congrArg (Faest.ofBytes 128) (congrArg (Faest.encrypt 4 10 · (bytesOf x)) this)

theorem bytesOf_append (x y : BitVec 128) : bytesOf (n := 256) (y ++ x) = flat [x, y] :=
  Faest.Enc.tab_eq 0 (flat_len _) fun j hj => b8_ext fun i hi => by
    show (bt (y ++ x) j).val.getLsbD i = _
    rw [bt_bit _ _ _ hi, BitVec.getLsbD_append, flat, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    split_ifs with c
    · rw [List.getD_append _ _ _ _ (by rw [bytesOf_len]; omega), bytesOf_getD _ (by omega), bt_bit _ _ _ hi]
    · rw [List.getD_append_right _ _ _ _ (by rw [bytesOf_len]; omega), bytesOf_len, bytesOf_getD _ (by omega), bt_bit _ _ _ hi]
      exact congrArg y.getLsbD (by omega)

theorem key256_spec (hI : Rounds I bits) (low high : B) :
    aes.aes256 I low high ⦃ c => Keyed bits c (Faest.aes 256 (bits high ++ bits low)) ⦄ := by
  unfold aes.aes256
  step with expand_spec hI as ⟨c, hc⟩
  refine keyed_iff.2 ⟨by simp, funext fun x => ?_⟩
  have := keyExpansion_eq (n := 2) (.inr rfl) [bits low, bits high] rfl 14
  rw [hc, Faest.aes_eq_encrypt (by decide), bytesOf_append]
  exact congrArg (Faest.ofBytes 128) (congrArg (Faest.encrypt 4 14 · (bytesOf x)) this)
end VrfRefine.Primitives.AesProof
