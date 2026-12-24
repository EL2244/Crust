import VrfRefine.Primitives.Proof.Permute8
/-! # Eight SHAKE128 streams -/
namespace VrfRefine.Primitives
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Fips204 Fips204.Keccak vrf_primitives
open Refine.Mldsa (st Rate)
open Refine.Mldsa.Sponge hiding took_run took_run_end Gives.read Gives.move Gives.next

theorem RATE_val : keccak8.RATE.val = 21 := by unfold keccak8.RATE; rfl
theorem le_bit (n k j : ℕ) : ((le n k).getD (j / 8) 0).val.testBit (j % 8) = (decide (j < 8 * n) && k.testBit j) := by
  by_cases h : j / 8 < n
  · rw [List.getD_eq_getElem _ _ (by rwa [Rust.le_length])]
    simp only [le, List.getElem_map, List.getElem_range, Fin.val_ofNat, show 256 = 2 ^ 8 from rfl, ← pow_mul,
      Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, show j % 8 + 8 * (j / 8) = j by omega, show j % 8 < 8 by omega,
      show j < 8 * n by omega]
  · rw [List.getD_eq_default _ _ (by rw [Rust.le_length]; omega)]; simp [show ¬ j < 8 * n by omega]
theorem xor8_run (x : keccak8.Xof8) (l : Usize) (w : Array U64 8#usize) (hl : l.val < 25) :
    keccak8.Xof8.xor x l w ⦃ y => y.pos = x.pos ∧ ∀ i, state y.states i =
      (state x.states i).setIfInBounds l.val (lane (state x.states i) l.val ^^^ (word w i).bv) ⦄ := by
  unfold keccak8.Xof8.xor keccak8.Xof8.xor_loop
  refine index_loop _ (fun k (y : keccak8.Xof8) => y.pos = x.pos ∧ ∀ i : Fin 8, state y.states i = if i.val < k then
    (state x.states i).setIfInBounds l.val (lane (state x.states i) l.val ^^^ (word w i).bv) else state x.states i)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' y hi e ⟨h1, h2⟩
    simp only [keccak8.Xof8.xor_loop.body, e, bind_tc_ok]
    rw [STREAMS_val] at hi
    step*
    refine ⟨_, rfl, h1, fun j => ?_⟩
    simp only
    rw [index_mut_back_post, a3_post, state_write y.states l i hi a2_post]
    split
    · rename_i c
      have := h2 j
      rw [if_neg (by simp [c])] at this
      rw [if_pos (by simp [c]), show i3.bv = _ from i3_post1, state_read hi a1_post i2_post, ← c, this, i1_post, c, word,
        getElem!_pos w.val _ (by simpa using hi)]
    · rename_i c
      have : j.val ≠ i.val := fun e => c (Fin.ext e)
      rw [h2 j]; congr 1; simp; omega
  · rintro it it' y e ⟨h1, h2⟩
    simp only [keccak8.Xof8.xor_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨y, rfl, h1, fun i => by rw [h2, if_pos (by rw [STREAMS_val]; exact i.isLt)]⟩
theorem absorb8_run {T M} (P : keccak8.Permute T) (x : keccak8.Xof8) (w) (hP : Permutes P) (h : Took8 x M) :
    keccak8.Xof8.absorb P x w ⦃ y => Took8 y fun i => M i ++ le 8 (word w i).val ⦄ := by
  obtain ⟨n, hp, h⟩ := h
  unfold keccak8.Xof8.absorb
  step with xor8_run x x.pos w (by omega) as ⟨y, y1, y2⟩
  have e : ∀ i, state y.states i = xorAt (taken 168 24 (M i)) ((M i).length % 168) (le 8 (word w i).val) := fun i => by
    rw [y2, (h i).2, taken_eq, xorAt_word _ _ _ (Rust.le_length ..) (by rw [(h i).1]; omega) (word w i).bv
      (fun j hj => by rw [le_bit]; simp [hj]; rfl), show (M i).length % 168 / 8 = x.pos.val by rw [(h i).1]; omega]
  have := RATE_val
  step as ⟨p, hp'⟩
  rw [y1] at hp'
  split
  · have c : p.val = 21 := by scalar_tac
    refine spec_bind (hP _) fun s hs => (spec_ok _).2 ?_
    refine ⟨n + 1, by simp; omega, fun i => ⟨by simp [(h i).1]; omega, ?_⟩⟩
    rw [taken_eq, taken_run_end (by omega) _ _ _ (by rw [(h i).1, Rust.le_length]; omega), hs, e, keccakF_eq_keccakP]
  · have c : p.val ≠ 21 := by scalar_tac
    refine (spec_ok _).2 ⟨n + 1, by simp; omega, fun i => ⟨by simp [(h i).1]; omega, ?_⟩⟩
    rw [taken_eq, taken_run (by omega) _ _ _ (by rw [(h i).1, Rust.le_length]; omega), e]
theorem bytes_ext {x y : Bytes} (h : x.length = y.length)
    (hb : ∀ j < 8 * x.length, (x.getD (j / 8) 0).val.testBit (j % 8) = (y.getD (j / 8) 0).val.testBit (j % 8)) : x = y := by
  refine List.ext_getElem h fun i h1 h2 => Fin.ext (Nat.eq_of_testBit_eq fun b => ?_)
  by_cases c : b < 8
  · have := hb (8 * i + b) (by omega)
    rwa [show (8 * i + b) / 8 = i by omega, show (8 * i + b) % 8 = b by omega, List.getD_eq_getElem _ _ h1,
      List.getD_eq_getElem _ _ h2] at this
  · have : 256 ≤ 2 ^ b := Nat.pow_le_pow_right (n := 2) (i := 8) (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (x[i].isLt.trans_le this), Nat.testBit_lt_two_pow (y[i].isLt.trans_le this)]
theorem stripe_words (b : Array U8 64#usize) (w) :
    keccak8.Xof8.absorb_stripe_loop { start := 0#usize, «end» := keccak8.STREAMS } b w ⦃ w =>
      ∀ i : Fin 8, le 8 (word w i).val = part (bytes b.val) (8 * i) 8 ⦄ := by
  unfold keccak8.Xof8.absorb_stripe_loop
  refine spec_mono (fill_loop _ (fun j (v : U64) => le 8 v.val = part (bytes b.val) (8 * j) 8) _ _ _ (by simp)
    (by simp [STREAMS_val]) ?_ ?_) ?_
  · intro i it it' w _ hi e _ _
    simp only [keccak8.Xof8.absorb_stripe_loop.body, e, bind_tc_ok]
    rw [STREAMS_val] at hi
    step as ⟨s, hs⟩
    step as ⟨a, ha⟩
    step with load_run s a (by simp [hs]; omega) as ⟨v, hv⟩
    step as ⟨z, hz⟩
    refine ⟨v, bytes_ext (by simp [part]; omega) fun j hj => ?_, by rw [hz]⟩
    rw [Rust.le_length] at hj
    rw [le_bit, part_getD _ _ _ _ (by omega), ← ha, show b.val = s.val by simp [hs], ← hv j hj]
    simp [hj]; rfl
  · intro it it' x e
    simp [keccak8.Xof8.absorb_stripe_loop.body, e]
  · exact fun r h i => h.1 i (Nat.zero_le _) (by simp [STREAMS_val])
theorem last_words (w : Array U64 8#usize) (n : Usize) (hn : n.val < 8) (z) :
    keccak8.Xof8.finish_with_loop { start := 0#usize, «end» := keccak8.STREAMS } w n z ⦃ v => ∀ i : Fin 8, ∀ j < 64,
      (word v i).bv.getLsbD j = ((le n.val (word w i).val ++ [0x1F]).getD (j / 8) 0).val.testBit (j % 8) ⦄ := by
  unfold keccak8.Xof8.finish_with_loop
  refine spec_mono (fill_loop _ (fun i (v : U64) => ∀ j < 64,
    v.bv.getLsbD j = ((le n.val (w.val[i]!).val ++ [0x1F]).getD (j / 8) 0).val.testBit (j % 8)) _ _ _ (by simp)
    (by simp [STREAMS_val]) ?_ ?_) ?_
  · intro i it it' x _ hi e _ _
    simp only [keccak8.Xof8.finish_with_loop.body, e, bind_tc_ok]
    rw [STREAMS_val] at hi
    step as ⟨a, ha⟩
    step as ⟨k, hk⟩
    step as ⟨o, ho, _⟩
    have ho' : o.val = 2 ^ k.val := by
      rw [ho, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by
        have := Nat.pow_lt_pow_right (a := 2) (by omega) (show k.val < 64 by omega); scalar_tac)
    have := Nat.two_pow_pos k.val
    step as ⟨m, hm, _⟩
    step as ⟨u, _, hu⟩
    step as ⟨k', hk'⟩
    step as ⟨d, _, hd⟩
    step as ⟨v, _, hv⟩
    step as ⟨y, hy⟩
    refine ⟨v, fun j hj => ?_, by rw [hy]⟩
    have hm' : (U64.bv m).getLsbD j = decide (j < 8 * n.val) := by
      rw [← hk, ← Nat.testBit_two_pow_sub_one, ← ho', ← hm]; rfl
    have hd' : ∀ n < 8, ∀ j < 64, (31#64 <<< (8 * n)).getLsbD j =
        (decide (8 * n ≤ j) && (([0x1F] : Bytes).getD (j / 8 - n) 0).val.testBit (j % 8)) := by decide +kernel
    have e : U64.bv v = (U64.bv a &&& U64.bv m) ^^^ 31#64 <<< (8 * n.val) := by
      rw [← hk', show U64.bv v = U64.bv u ^^^ U64.bv d from hv, show U64.bv u = _ from hu, show U64.bv d = _ from hd]; rfl
    show (U64.bv v).getLsbD j = _
    rw [e, BitVec.getLsbD_xor, BitVec.getLsbD_and, hm', hd' _ hn j hj, getElem!_pos w.val _ (by simpa using hi), ← ha]
    by_cases c : j < 8 * n.val
    · rw [List.getD_append _ _ _ _ (by rw [Rust.le_length]; omega), le_bit]; simp [c, show ¬ 8 * n.val ≤ j by omega]; rfl
    · rw [List.getD_append_right _ _ _ _ (by rw [Rust.le_length]; omega), Rust.le_length]; simp [c, show 8 * n.val ≤ j by omega]
  · intro it it' x e
    simp [keccak8.Xof8.finish_with_loop.body, e]
  · exact fun r h i => h.1 i (Nat.zero_le _) (by simp [STREAMS_val])
theorem finish_with_run {M} (x : keccak8.Xof8) (w) (n : Usize) (hn : n.val < 8) (h : Took8 x M) :
    keccak8.Xof8.finish_with x w n ⦃ s => Gives8 s (fun i => shake128 (M i ++ le n.val (word w i).val)) 0 ⦄ := by
  obtain ⟨m, hp, h⟩ := h
  unfold keccak8.Xof8.finish_with
  have := RATE_val
  step
  step with last_words w n hn as ⟨v, hv⟩
  step with xor8_run x x.pos v (by omega) as ⟨y, y1, y2⟩
  step as ⟨l, hl⟩
  step as ⟨t, _, ht⟩
  step with xor8_run y l _ (by omega) as ⟨z, z1, z2⟩
  refine ⟨by simp [this], state z.states, 0, by simp [this], fun i => ⟨rfl, fun j => ?_⟩⟩
  have e : (M i).length % 168 = 8 * x.pos.val := by rw [(h i).1]; omega
  obtain ⟨u, u1, u2⟩ := xorAt_word_aux (taken 168 24 (M i)) x.pos.val (le n.val (word w i).val ++ [0x1F]) (by simp; omega)
  have hu : u = (word v i).bv := BitVec.eq_of_getLsbD_eq fun j hj => by rw [u2 j hj, hv i j hj]
  rw [xorAt_snoc, Rust.le_length] at u1
  simp only [shake128, sponge]
  rw [absorb_eq_absorbP, absorbP_pad (by omega) 24 0x1F (by decide), Function.iterate_succ_apply,
    taken_run (by omega) _ _ _ (by rw [Rust.le_length]; omega), List.length_append, Rust.le_length,
    (within 168 _ _ (by omega) (by omega)).2, e, u1, hu, z2, y2, (h i).2, taken_eq, ← keccakF_eq_keccakP, xorByte,
    show l.val = 20 by omega, show (word (Std.Array.repeat 8#usize t) i).bv = BitVec.ofNat 64 (0x80 : Fin 256) <<< (8 * ((168 - 1) % 8)) by
      rw [show word (Std.Array.repeat 8#usize t) i = t by fin_cases i <;> rfl]; exact ht.trans (by decide +kernel)]
theorem squeeze8_run {T f n} (P : keccak8.Permute T) (s : keccak8.Stream8) (hP : Permutes P) (h : Gives8 s f n) :
    keccak8.Stream8.squeeze P s ⦃ w t => (∀ i, le 8 (word w i).val = Refine.Mldsa.read (f i) (8 * n) 8) ∧ Gives8 t f (n + 1) ⦄ := by
  obtain ⟨hp, Z, k, hn, h⟩ := h
  unfold keccak8.Stream8.squeeze
  have := RATE_val
  apply spec_bind (Pₘ := fun (q : keccak8.States × Usize) => q.2.val < 21 ∧ ∃ k, n = 21 * k + q.2.val ∧
    ∀ i, state q.1 i = keccakF^[k + 1] (Z i))
  · split
    · have c : s.pos.val = 21 := by scalar_tac
      refine spec_bind (hP _) fun t ht => (spec_ok _).2 ?_
      exact ⟨by simp, k, by simp; omega, fun i => by rw [ht, (h i).1, Function.iterate_succ_apply']⟩
    · have c : s.pos.val ≠ 21 := by scalar_tac
      exact (spec_ok _).2 ⟨by simp; omega, k - 1, by simp; omega, fun i => by rw [(h i).1, show k - 1 + 1 = k by omega]⟩
  · rintro ⟨t, p⟩ ⟨h1, k, h2, h3⟩
    simp only at h1 h2 h3
    step as ⟨w, hw⟩
    step as ⟨q, hq⟩
    refine ⟨fun i => List.ext_getElem (by simp [le, Refine.Mldsa.read]) fun b b1 b2 => ?_, by simp; omega, Z, k + 1, by simp; omega,
      fun i => ⟨h3 i, (h i).2⟩⟩
    rw [Rust.le_length] at b1
    simp only [le, Refine.Mldsa.read, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [(h i).2, show (8 * n + b) / 168 = k by omega, ← h3, readByte, show (8 * n + b) % 168 / 8 = p.val by omega,
      show (8 * n + b) % 168 % 8 = b by omega, lane_state _ _ _ (by omega), getElem!_pos t.val _ (by simp; omega), ← hw,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_mul]
    rfl
theorem words_stripe (w : Array U64 8#usize) (b : Array U8 64#usize) :
    keccak8.Stream8.squeeze_stripe_loop { start := 0#usize, «end» := keccak8.STREAMS } w b ⦃ b =>
      ∀ i : Fin 8, part (bytes b.val) (8 * i) 8 = le 8 (word w i).val ⦄ := by
  unfold keccak8.Stream8.squeeze_stripe_loop
  refine index_loop _ (fun k (b : Array U8 64#usize) => ∀ j < 8 * k, (b.val[j]!).val = (w.val[j / 8]!).val / 256 ^ (j % 8) % 256)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' b hi e h
    simp only [keccak8.Stream8.squeeze_stripe_loop.body, e, bind_tc_ok]
    rw [STREAMS_val] at hi
    step as ⟨s, back, hs, hback⟩
    step as ⟨a, ha⟩
    step as ⟨v, hv⟩
    have hl : s.val.length = 64 := by simp [hs]
    step with store_run s a v (by omega) as ⟨o, o1, o2, o3⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    rw [hback, show (b.from_slice o).val = o.val by simp [Array.from_slice, o1, hl]]
    by_cases c : j < 8 * i.val
    · rw [o2 j (by omega), show s.val = b.val by simp [hs], h j c]
    · have := o3 (j % 8) (by omega)
      rw [show a.val + j % 8 = j by omega] at this
      rw [this, show j / 8 = i.val by omega, getElem!_pos w.val _ (by simpa using hi), ← hv, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, pow_mul]
      rfl
  · intro it it' b e h
    simp only [keccak8.Stream8.squeeze_stripe_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨b, rfl, fun i => List.ext_getElem (by simp [le, part]; omega) fun j j1 j2 => Fin.ext ?_⟩
    rw [Rust.le_length] at j2
    have := h (8 * i + j) (by rw [STREAMS_val]; omega)
    rw [show (8 * i.val + j) / 8 = i.val by omega, show (8 * i.val + j) % 8 = j by omega, getElem!_pos _ _ (by simp; omega)] at this
    simpa [part, bytes, le, word, byte] using this

theorem shake8 : Shake8 where
  permute := permute_run
  portable := permute_run
  new := (spec_ok _).2 ⟨0, rfl, fun i => ⟨rfl, by rw [taken_eq, taken_nil]; revert i; decide +kernel⟩⟩
  clone x := by simp [keccak8.Xof8.Insts.CoreCloneClone.clone, keccak8.States.Insts.CoreCloneClone.clone, lift]
  absorb T P x M w := absorb8_run P x w
  absorbStripe T P x M b hP h := by
    unfold keccak8.Xof8.absorb_stripe
    step with stripe_words as ⟨w, hw⟩
    simpa only [hw] using absorb8_run P x w hP h
  finishWith x M w n := finish_with_run x w n
  finish x M h := by unfold keccak8.Xof8.finish; simpa [le] using finish_with_run x (Std.Array.repeat 8#usize 0#u64) 0#usize (by simp) h
  squeeze T P s f n := squeeze8_run P s
  squeezeStripe T P s f n hP h := by
    unfold keccak8.Stream8.squeeze_stripe
    step with squeeze8_run P s hP h as ⟨w, t, hw, ht⟩
    step with words_stripe as ⟨b, hb⟩
    exact ⟨fun i => (hb i).trans (hw i), ht⟩
end VrfRefine.Primitives
