import VrfRefine.Primitives.Statement
import Refine.Mldsa.Proof.Keccak
/-! # SHAKE

The rounds, load and store are those of the crate mldsa of note 000001, word for word, so its lemmas hold for them. The
loops follow Refine/Mldsa/Proof/Keccak.lean. -/
namespace VrfRefine.Primitives
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Fips204 Fips204.Keccak vrf_primitives
open Refine.Mldsa (st Rate read)
open Refine.Mldsa.Sponge hiding took_run took_run_end Gives.read Gives.move Gives.next

theorem RC_eq : keccak.RC = mldsa.keccak.RC := by unfold keccak.RC mldsa.keccak.RC; rfl
theorem RHO_eq : keccak.RHO = mldsa.keccak.RHO := by unfold keccak.RHO mldsa.keccak.RHO; rfl
theorem row_eq : keccak.keccak_row = mldsa.keccak.keccak_row := by
  unfold keccak.keccak_row keccak.keccak_row_loop0 keccak.keccak_row_loop0.body; rw [RHO_eq]; rfl
theorem round_eq : keccak.keccak_round = mldsa.keccak.keccak_round := by unfold keccak.keccak_round; rw [row_eq]; rfl
theorem f_loop_eq : keccak.keccak_f_loop = mldsa.keccak.keccak_p_loop := by
  unfold keccak.keccak_f_loop keccak.keccak_f_loop.body; rw [round_eq, RC_eq]; rfl
theorem keccakF_rounds (A : State) : Refine.Mldsa.Round.rounds 0 24 A = keccakF A := by
  rw [keccakF_form]; unfold Refine.Mldsa.Round.rounds; simp
@[local step] theorem f_run (a : Array U64 25#usize) : keccak.keccak_f a ⦃ b => st b = keccakF (st a) ⦄ := by
  unfold keccak.keccak_f
  rw [f_loop_eq, ← keccakF_rounds]
  exact Refine.Mldsa.Round.pairs_spec (st a) 0 a _ 0#usize (by simp) (by simp) rfl
theorem load_run (data : Slice U8) (a : Usize) (h : a.val + 8 ≤ data.val.length) :
    keccak.load data a ⦃ v => ∀ j < 64, v.bv.getLsbD j = ((bytes data.val).getD (a.val + j / 8) 0).val.testBit (j % 8) ⦄ :=
  Refine.Mldsa.keccak_load_spec data a h
theorem store_run (out : Slice U8) (a : Usize) (w : U64) (h : a.val + 8 ≤ out.val.length) :
    keccak.store out a w ⦃ o => o.val.length = out.val.length ∧ (∀ j, j < a.val ∨ a.val + 8 ≤ j → o.val[j]! = out.val[j]!) ∧
      ∀ k < 8, (o.val[a.val + k]!).val = (w.bv >>> (8 * k)).toNat % 256 ⦄ := Refine.Mldsa.keccak_store_spec out a w h

theorem xor_run (x : keccak.Xof) (p : Usize) (b : U8) (hp : p.val < 200) :
    keccak.Xof.xor x p b ⦃ y => st y.state = xorByte (st x.state) p.val (byte b) ∧ y.rate = x.rate ∧ y.pos = x.pos ⦄ := by
  unfold keccak.Xof.xor
  step*
  rw [a_post, st_set, xorByte, i4_post,
    show i6.bv = i5.bv ^^^ i3.bv from i6_post1, lane_of i5_post, i4_post, show i3.bv = i.bv <<< i2.val from i3_post1,
    i2_post, i1_post, i_post]
  congr 3
  apply BitVec.eq_of_toNat_eq; simp [byte]
theorem taken_eq (r : ℕ) (M : Bytes) : xorBlock (absorb r M) (M.drop (r * (M.length / r))) = taken r 24 M := by
  rw [absorb_eq_absorbP]; rfl
theorem took_run {x y : keccak.Xof} {r M} (h : Took x r M) (w : Bytes) (hs : st y.state = xorAt (st x.state) x.pos.val w)
    (h1 : y.rate = x.rate) (hp : y.pos.val = x.pos.val + w.length) (hn : y.pos.val < r) : Took y r (M ++ w) := by
  obtain ⟨hr, e1, e4, e5⟩ := h
  refine ⟨hr, h1 ▸ e1, ?_, ?_⟩
  · rw [List.length_append, (within r _ _ hr.1 (by omega)).2]; omega
  · rw [taken_eq, taken_run hr.1 _ _ _ (by omega), hs, e4, e5, taken_eq]
theorem took_run_end {x y : keccak.Xof} {r M} (h : Took x r M) (w : Bytes)
    (hs : st y.state = keccakF (xorAt (st x.state) x.pos.val w)) (h1 : y.rate = x.rate) (hp : y.pos.val = 0)
    (hn : x.pos.val + w.length = r) : Took y r (M ++ w) := by
  obtain ⟨hr, e1, e4, e5⟩ := h
  refine ⟨hr, h1 ▸ e1, ?_, ?_⟩
  · rw [List.length_append, (at_end r _ _ hr.1 (by omega)).2]; omega
  · rw [taken_eq, taken_run_end hr.1 _ _ _ (by omega), hs, e4, e5, taken_eq, keccakF_eq_keccakP]
theorem Gives.read {s : keccak.Stream} {f i} (h : Gives s f i) (m : ℕ) (hm : s.pos.val + m < s.rate.val) :
    f (i + m) = readByte (st s.state) (s.pos.val + m) := by
  obtain ⟨-, -, Z, k, hf, hs, hi⟩ := h
  obtain ⟨e1, e2⟩ := mul_add_div' s.rate.val k (s.pos.val + m) hm
  rw [hf, hs, hi, Nat.add_assoc, e1, e2]
theorem Gives.move {s t : keccak.Stream} {f i} (h : Gives s f i) (m : ℕ) (hs : t.state = s.state) (h1 : t.rate = s.rate)
    (hp : t.pos.val = s.pos.val + m) (hm : t.pos.val ≤ t.rate.val) : Gives t f (i + m) := by
  obtain ⟨hr, -, Z, k, hf, e1, e2⟩ := h
  exact ⟨h1 ▸ hr, hm, Z, k, by rw [h1]; exact hf, by rw [hs]; exact e1, by rw [h1]; omega⟩
theorem Gives.next {s t : keccak.Stream} {f i} (h : Gives s f i) (hp : s.pos = s.rate)
    (hs : st t.state = keccakF (st s.state)) (h1 : t.rate = s.rate) (h0 : t.pos.val = 0) : Gives t f i := by
  obtain ⟨hr, -, Z, k, hf, e1, e2⟩ := h
  refine ⟨h1 ▸ hr, by omega, Z, k + 1, by rw [h1]; exact hf, ?_, ?_⟩
  · rw [hs, e1, Function.iterate_succ_apply']
  · rw [e2, h1, h0, hp, Nat.mul_succ, Nat.add_zero]

theorem absorb_loop_run {r M} (x : keccak.Xof) (data : Slice U8) (a : Usize) (ha : a.val ≤ data.val.length)
    (h : Took x r (M ++ (bytes data.val).take a.val)) :
    keccak.Xof.absorb_loop x data a ⦃ y => Took y r (M ++ bytes data.val) ⦄ := by
  unfold keccak.Xof.absorb_loop
  apply loop.spec_decr_nat (fun q => data.val.length - q.2.val)
    (fun q => q.2.val ≤ data.val.length ∧ Took q.1 r (M ++ (bytes data.val).take q.2.val))
  · rintro ⟨y, b⟩ ⟨hb, hy⟩
    simp only at hb hy ⊢
    unfold keccak.Xof.absorb_loop.body
    have hr := hy.1
    have hp : y.pos.val < r := by rw [hy.2.2.1]; exact Nat.mod_lt _ hr.1
    have hyr : y.rate.val = r := hy.2.1
    obtain ⟨hr0, hr8, hr200⟩ := hr
    dsimp only
    split
    · rename_i hlt
      have hlt : b.val < data.val.length := by scalar_tac
      step as ⟨i1, hi1⟩
      apply WP.spec_bind (Pₘ := fun (q : Array U64 25#usize × Usize × Usize × Usize) =>
        ∃ k, 0 < k ∧ q.2.2.2.val = b.val + k ∧ q.2.2.2.val ≤ data.val.length ∧ q.2.2.1.val = y.pos.val + k ∧
          q.2.2.1.val ≤ r ∧ st q.1 = xorAt (st y.state) y.pos.val (part (bytes data.val) b.val k) ∧ q.2.1 = y.rate)
      · split
        · rename_i c0
          have c0 : y.pos.val % 8 = 0 := by rw [← hi1, c0]; rfl
          step as ⟨i7, hi7⟩
          split
          · rename_i c8
            have c8 : b.val + 8 ≤ data.val.length := by scalar_tac
            step with load_run data b c8 as ⟨w, hw⟩
            step*
            refine ⟨8, by omega, by omega, by omega, by omega, by omega, ?_⟩
            rw [a1_post, st_set, show i9.bv = i8.bv ^^^ w.bv from i9_post1, lane_of i8_post, i7_post,
              xorAt_word _ _ _ (by simp [part]; omega) c0 w.bv fun j hj => by
                rw [hw j hj, part_getD _ _ _ _ (by omega)]]
          · step as ⟨i8, h8⟩
            step with xor_run y y.pos i8 (by omega) as ⟨y1, s1, s2, s5⟩
            step*
            refine ⟨1, by omega, by omega, by omega, by rw [s5] at *; omega, by rw [s5] at *; omega,
              by rw [s1, ← xorAt_one, xorAt_byte data b hlt i8 h8], s2⟩
        · step as ⟨i8, h8⟩
          step with xor_run y y.pos i8 (by omega) as ⟨y1, s1, s2, s5⟩
          step*
          refine ⟨1, by omega, by omega, by omega, by rw [s5] at *; omega, by rw [s5] at *; omega,
            by rw [s1, ← xorAt_one, xorAt_byte data b hlt i8 h8], s2⟩
      · rintro ⟨a1, i2, i5, at1⟩ ⟨k, hk0, e1, e2, e3, e4, e5, e6⟩
        simp only at e1 e2 e3 e4 e5 e6
        have ht : (M ++ (bytes data.val).take b.val) ++ part (bytes data.val) b.val k = M ++ (bytes data.val).take at1.val := by
          simp only [e1, List.take_add, List.append_assoc, part]
        have hkl : (part (bytes data.val) b.val k).length = k := by simp [part]; omega
        step*
        · have hc : i5.val = r := by rw [‹i5 = i2›, e6, hyr]
          refine ⟨e2, ?_, by omega⟩
          rw [← ht]
          exact took_run_end hy _ (by show st a1 = _; rw [a1_post, e5]) e6 rfl (by omega)
        · have hc : i5.val ≠ r := fun e => ‹¬ i5 = i2› (by scalar_tac)
          refine ⟨e2, ?_, by omega⟩
          rw [← ht]
          exact took_run hy _ e5 e6 (by simp only; omega) (by simp only; omega)
    · step*
      have : b.val = data.val.length := by scalar_tac
      rw [this, List.take_of_length_le (by simp)] at hy
      exact hy
  · exact ⟨ha, h⟩
theorem finish_run {r M} (x : keccak.Xof) (h : Took x r M) : keccak.Xof.finish x ⦃ s => Gives s (sponge r 0x1F M) 0 ⦄ := by
  obtain ⟨hr, e1, e4, e5⟩ := h
  have hlt := Nat.mod_lt M.length hr.1
  unfold keccak.Xof.finish
  step with xor_run x x.pos 31#u8 (by have := hr.2.2; omega) as ⟨y1, s1, s2, s5⟩
  step as ⟨i, hi⟩
  step with xor_run y1 i 128#u8 (by have := hr.2.2; rw [hi, s2]; omega) as ⟨y2, t1, t2, t5⟩
  step as ⟨a, ha⟩
  refine ⟨by rw [t2, s2, e1]; exact hr, by simp, absorb r (pad r 0x1F M), 0, fun j => by rw [t2, s2, e1, sponge_form], ?_, by simp⟩
  rw [Function.iterate_zero_apply, absorb_eq_absorbP, absorbP_pad hr.1 24 0x1F (by decide) M]
  show st a = _
  rw [ha, t1, s1, hi, s2, e1, e4, e5, taken_eq, keccakF_eq_keccakP]
  rfl
theorem gives_byte {s : keccak.Stream} {f i} (h : Gives s f i) (hp : s.pos.val < s.rate.val) (x : U64) (y : U8)
    (hx : x.bv = lane (st s.state) (s.pos.val / 8) >>> (8 * (s.pos.val % 8))) (hy : y.val = x.val % 256) : byte y = f i := by
  have := Gives.read h 0 (by omega)
  simp only [Nat.add_zero] at this
  rw [this]; exact readByte_cast _ _ x y hx hy
theorem next_run {f i} (y : keccak.Stream) (hy : Gives y f i) :
    (if y.pos = y.rate then do let a1 ← keccak.keccak_f y.state; ok (a1, 0#usize) else ok (y.state, y.pos))
      ⦃ (p : Array U64 25#usize × Usize) => p.2.val < y.rate.val ∧ Gives { state := p.1, rate := y.rate, pos := p.2 } f i ⦄ := by
  have hpr : y.pos.val ≤ y.rate.val := hy.2.1
  have := hy.1.1
  split
  · rename_i c
    step*
    exact ⟨by simp; omega, Gives.next hy c ‹st _ = keccakF _› rfl rfl⟩
  · rename_i c
    have c : y.pos.val < y.rate.val := by have : y.pos.val ≠ y.rate.val := fun e => c (by scalar_tac); omega
    exact (WP.spec_ok _).2 ⟨c, hy⟩
theorem squeeze_loop_run {f i} (s : keccak.Stream) (out : Slice U8) (a : Usize) (ha : a.val ≤ out.val.length)
    (h : Gives s f (i + a.val)) (ho : ∀ j < a.val, byte (out.val[j]!) = f (i + j)) :
    keccak.Stream.squeeze_loop s out a ⦃ t y => y.val.length = out.val.length ∧
      (∀ j < out.val.length, byte (y.val[j]!) = f (i + j)) ∧ Gives t f (i + out.val.length) ⦄ := by
  unfold keccak.Stream.squeeze_loop
  apply loop.spec_decr_nat (fun q => out.val.length - q.2.2.val)
    (fun q => q.2.1.val.length = out.val.length ∧ q.2.2.val ≤ out.val.length ∧ Gives q.1 f (i + q.2.2.val) ∧
      ∀ j < q.2.2.val, byte (q.2.1.val[j]!) = f (i + j))
  · rintro ⟨y, o, b⟩ ⟨hl, hb, hy, hj⟩
    simp only at hl hb hy hj ⊢
    unfold keccak.Stream.squeeze_loop.body
    obtain ⟨hr0, hr8, hr200⟩ := hy.1
    dsimp only
    split
    · rename_i hlt
      have hlt : b.val < out.val.length := by scalar_tac
      apply WP.spec_bind (next_run y hy)
      rintro ⟨a1, p⟩ ⟨hp, g⟩
      simp only at hp g
      have g1 := g.1
      step*
      · have c0 : p.val % 8 = 0 := by rw [← i2_post, ‹i2 = 0#usize›]; rfl
        have c8 : b.val + 8 ≤ o.val.length := by scalar_tac
        step with store_run o b i6 c8 as ⟨out1, s1, s2, s3⟩
        step*
        have hp8 : p.val + 8 ≤ y.rate.val := by omega
        refine ⟨by rw [s1, hl], by omega, ?_, fun j hj' => ?_, by omega⟩
        · rw [at1_post, ← Nat.add_assoc]
          exact Gives.move g 8 rfl rfl (by simp [i7_post]) (by simp [i7_post]; omega)
        · by_cases e : j < b.val
          · rw [s2 j (.inl e)]; exact hj j e
          · obtain ⟨k, rfl⟩ : ∃ k, j = b.val + k := ⟨j - b.val, by omega⟩
            have hk : k < 8 := by omega
            have := Gives.read g k (by simp; omega)
            simp only at this
            rw [← Nat.add_assoc, this]
            apply Fin.ext
            rw [byte_val, s3 k hk, readByte, show (p.val + k) / 8 = p.val / 8 by omega,
              show (p.val + k) % 8 = k by omega, show i6.bv = lane (st a1) (p.val / 8) by rw [lane_of i6_post, i5_post]]
            simp
      all_goals
        have hb10 : byte i10 = f (i + b.val) := gives_byte g hp i9 i10
          (by rw [show i9.bv = i6.bv >>> i8.val from i9_post1, lane_of i6_post, i5_post, i8_post, i7_post])
          (by rw [i10_post]; simp)
        refine ⟨by rw [s_post]; simp [hl], by omega, ?_, fun j hj' => ?_, by omega⟩
        · rw [at1_post, ← Nat.add_assoc]
          exact Gives.move g 1 rfl rfl (by simp [i11_post]) (by simp [i11_post]; omega)
        · rw [s_post]
          by_cases e : j = b.val
          · subst e; simp [hl, hlt, hb10]
          · have := hj j (by omega)
            simp only [List.getElem!_eq_getElem?_getD] at this ⊢
            simp [Ne.symm e, this]
    · step*
  · exact ⟨rfl, ha, h, ho⟩
theorem squeeze_run {f i} (s : keccak.Stream) (out : Slice U8) (h : Gives s f i) : keccak.Stream.squeeze s out ⦃ t y =>
    y.val.length = out.val.length ∧ bytes y.val = read f i out.val.length ∧ Gives t f (i + out.val.length) ⦄ := by
  apply spec_mono (squeeze_loop_run s out 0#usize (by simp) (by simpa using h) (by simp))
  rintro ⟨t, y⟩ ⟨h1, h2, h3⟩
  refine ⟨h1, List.ext_getElem (by simp [Refine.Mldsa.read, h1]) fun j j1 j2 => ?_, h3⟩
  have := h2 j (by simpa [h1] using j1)
  rw [getElem!_pos y.val j (by simpa using j1)] at this
  simp [bytes, Refine.Mldsa.read, this]

theorem xof_eq (r : ℕ) : xof r = sponge r 0x1F := by
  unfold xof; split_ifs with a b
  exacts [a ▸ shake128_form, b ▸ shake256_form, rfl]
theorem shake : Shake where
  permute := f_run
  new128 := (spec_ok _).2 ⟨⟨by decide, by decide, by decide⟩, rfl, rfl, by rw [taken_eq, taken_nil]; exact st_zero⟩
  new256 := (spec_ok _).2 ⟨⟨by decide, by decide, by decide⟩, rfl, rfl, by rw [taken_eq, taken_nil]; exact st_zero⟩
  absorb x r M data h := absorb_loop_run x data 0#usize (by simp) (by simpa using h)
  chain x r M data h := absorb_loop_run x data 0#usize (by simp) (by simpa using h)
  clone x := by
    unfold keccak.Xof.Insts.CoreCloneClone.clone
    step*
    subst a_post
    simp [core.clone.impls.CloneUsize.clone, lift]
  finish x r M := xof_eq r ▸ finish_run x
  byte s f i h := by
    unfold keccak.Stream.byte
    apply WP.spec_bind (next_run s h)
    rintro ⟨a, p⟩ ⟨hp, g⟩
    simp only at hp g
    have := g.1.2.2
    step*
    refine ⟨gives_byte g hp i5 byte ?_ (by rw [byte_post]; simp), Gives.move g 1 rfl rfl (by simp [i6_post])
      (by simp [i6_post]; omega)⟩
    rw [show i5.bv = i2.bv >>> i4.val from i5_post1, lane_of i2_post, i1_post, i4_post, i3_post]
  squeeze s f i out := squeeze_run s out
  read s f i N h := by
    unfold keccak.Stream.read
    step as ⟨o, back, ho, hback⟩
    step with squeeze_run s o h as ⟨t, y, l1, l2, l3⟩
    have l : o.val.length = N.val := by rw [ho]; simp
    rw [hback, ← l]
    refine ⟨?_, l3⟩
    simp only [Array.from_slice]
    rw [dif_pos (by rw [l1, l])]
    simpa using l2
end VrfRefine.Primitives
