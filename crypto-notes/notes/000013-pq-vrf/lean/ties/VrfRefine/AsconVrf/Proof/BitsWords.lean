import VrfRefine.AsconVrf.Proof.Abs
import Vrf.Symmetric.Proof.Bytes
import VrfRefine.Vole.Words
/-! # Bits of words -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf bit_xor bit_of_lt)
open Cipher (Blk Dg num mno)
open VrfRefine.Primitives (el)
open VrfRefine.Vole
open primitives

@[simp] theorem blk_xor (a b : U128) : blk (a ^^^ b) = blk a + blk b := by funext i; simp [blk, bit_xor]
theorem blk_injective : Function.Injective blk := fun _ _ h => word_ext fun i l => congrFun h ⟨i, l⟩
theorem blk_num (a : U128) : blk a = num a.val := rfl
theorem word_el (a : U128) : (el a).word = a.val := rfl
theorem toK_blk (a : U128) : toK (blk a) = el a := by
  rw [← LinearEquiv.eq_symm_apply]; funext i; rw [toK_symm]; rfl
theorem ofWord_val (a : U128) : Gf.ofWord a.val = el a := Gf.ofWord_word (el a)
@[simp] theorem el_xor (a b : U128) : el (a ^^^ b) = el a + el b := by rw [← toK_blk, blk_xor, map_add, toK_blk, toK_blk]
@[simp] theorem blk_zero : blk 0#u128 = 0 := by funext i; simp [blk]
@[simp] theorem el_zero : el 0#u128 = 0 := by rw [← toK_blk, blk_zero, map_zero]
theorem str_bits {N : Usize} (a : Array U8 N) {n} (h : n = 8 * N.val) : str (bits n a) = bytes a.val := by
  subst h; rw [bits, str_get _ _ (by simp)]; simp
theorem bitAt_bytes (l : List U8) (k : ℕ) : bitAt (bytes l) k = bit l[k / 8]!.val (k % 8) := by
  unfold bitAt
  by_cases h : k / 8 < l.length
  · rw [bytes_getD h, getElem!_pos l _ h]
  · rw [getElem!_neg l _ h, List.getD_eq_default _ _ (by simpa using h)]; rfl
theorem bitAt_le (n w k : ℕ) : bitAt (le n w) k = if k < 8 * n then bit w k else 0 := by
  unfold bitAt
  split
  · rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [le, List.getElem_map, List.getElem_range, Fin.val_ofNat]
    rw [show 256 = 2 ^ 8 from rfl, bit_mod, ← pow_mul, bit_div, if_pos (by omega), Nat.div_add_mod]
  · rw [List.getD_eq_default _ _ (by simp; omega)]; simp
theorem le_pack (n w : ℕ) : le n w = pack n (bit w) :=
  ext_bitAt (by simp) fun k _ => by rw [bitAt_le, bitAt_pack]
theorem u128_to_le (x : U128) : bytes (core.num.U128.to_le_bytes x).val = le 16 x.val := by
  simpa [core.num.U128.to_le_bytes] using toLE_bytes 16 x.bv
theorem str_blk (a : U128) : str (blk a) = pack 16 (bit a.val) :=
  (eq_put Fin.val_injective (by simp) (fun i h => by rw [bitAt_pack, if_pos (by omega)]; rfl)
    fun k h e => (e ⟨k, by omega⟩ rfl).elim).symm

@[step] theorem load_spec (b : Slice U8) (a n : Usize) (h : n.val ≤ 16) (l : a.val + n.val ≤ b.val.length) :
    bits.load b a n ⦃ r => ∀ k, bit r.val k = if k < 8 * n.val then bitAt (bytes b.val) (8 * a.val + k) else 0 ⦄ := by
  unfold bits.load bits.load_loop
  refine index_loop _ (fun i (r : U128) => ∀ k, bit r.val k = if k < 8 * i then bitAt (bytes b.val) (8 * a.val + k) else 0)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e hr
    unfold bits.load_loop.body
    simp only [e, bind_tc_ok, lift]
    step as ⟨i1, h1⟩
    step with sget as ⟨x, hx⟩
    step as ⟨i4, h4⟩
    step as ⟨y, hy, _⟩
    refine ⟨_, rfl, fun k => ?_⟩
    have : (UScalar.cast .U128 x).val = x.val := by simp
    rw [UScalar.val_or, bit_or, hr, hy, size128, bit_shl_mod, this, h4]
    by_cases c : k < 8 * i.val
    · rw [if_pos c, if_neg (by omega), if_pos (by omega)]; simp
    · by_cases d : k < 8 * (i.val + 1)
      · rw [if_neg c, if_pos (by omega), if_pos d, bitAt_bytes, hx, h1, show (8 * a.val + k) / 8 = a.val + i.val by omega,
          show (8 * a.val + k) % 8 = k - 8 * i.val by omega]
        simp
      · rw [if_neg c, if_neg d, bit_high x (by simp; omega)]; simp
  · intro it it' r e hr
    unfold bits.load_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
@[step] theorem store_spec (v : alloc.vec.Vec U8) (w : U128) (n : Usize) (h : n.val ≤ 16) (l : v.val.length + n.val ≤ Usize.max) :
    bits.store v w n ⦃ r => bytes r.val = bytes v.val ++ pack n.val (bit w.val) ⦄ := by
  unfold bits.store
  simp only [lift, bind_tc_ok]
  step as ⟨s, hs, hl⟩
  step as ⟨r, hr⟩
  rw [hr, bytes_append, hs]
  congr 1
  simp only [Array.val_to_slice, List.slice_zero_j]
  rw [bytes_take, u128_to_le]
  refine ext_bitAt (by simp; omega) fun k _ => ?_
  rw [bitAt_take, bitAt_le, bitAt_pack]
  split_ifs <;> first | rfl | omega
@[step] theorem bit_spec (w : U128) (i : Usize) (h : i.val < 128) : bits.bit w i ⦃ r => r = w.val.testBit i.val ⦄ := by
  unfold bits.bit
  simp only [lift, bind_tc_ok]
  step as ⟨x, hx, _⟩
  rw [Nat.testBit, ← hx, Nat.and_comm, Nat.and_one_is_mod]
  simp only [UScalar.eq_equiv, UScalar.val_and]
  rcases Nat.mod_two_eq_zero_or_one x.val with c | c <;> simp [c]
@[step] theorem mask_spec (b : Bool) : bits.mask b ⦃ r => ∀ x : U128, x &&& r = if b then x else 0#u128 ⦄ := by
  unfold bits.mask
  simp only [lift, bind_tc_ok]
  step as ⟨n, hn⟩
  step as ⟨m, hm⟩
  step as ⟨y, hy, _⟩
  have : (y ||| UScalar.cast .U128 m).val = if b then 2 ^ 128 - 1 else 0 := by
    have : (UScalar.cast .U128 m).val = n.val := by simp [hm]
    rw [UScalar.val_or, hy, this, hn, size128]
    cases b <;> decide +kernel
  intro x
  refine word_ext fun i l => ?_
  rw [UScalar.val_and, bit_and, this]
  cases b
  · simp
  · rw [if_pos rfl, bit_ones, if_pos (show i < 128 from l)]; simp
theorem bit_smul {M : Type} [AddCommGroup M] [Module F2 M] (w i : ℕ) (x : M) : bit w i • x = if w.testBit i then x else 0 := by
  unfold bit; split <;> simp
theorem el_of_blk {r : U128} {s : Finset ℕ} {c : ℕ → F2} {f : ℕ → U128} (h : blk r = ∑ i ∈ s, c i • blk (f i)) :
    el r = ∑ i ∈ s, c i • el (f i) := by simp only [← toK_blk, h, map_sum, map_smul]
@[step] theorem combine_spec (b : Slice U128) (w : U128) (h : b.val.length ≤ 128) :
    bits.combine b w ⦃ r => blk r = ∑ i ∈ Finset.range b.val.length, bit w.val i • blk b.val[i]! ∧
      el r = ∑ i ∈ Finset.range b.val.length, bit w.val i • el b.val[i]! ⦄ := by
  unfold bits.combine bits.combine_loop
  refine index_loop _ (fun k r => blk r = ∑ i ∈ Finset.range k, bit w.val i • blk b.val[i]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e hr
    unfold bits.combine_loop.body
    simp only [e, bind_tc_ok, lift]
    step with sget as ⟨x, hx⟩
    step as ⟨c, hc⟩
    step as ⟨m, hm⟩
    refine ⟨_, rfl, ?_⟩
    rw [blk_xor, hr, Finset.sum_range_succ, hm, bit_smul, hc, hx]
    split <;> simp
  · intro it it' r e hr
    unfold bits.combine_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr, el_of_blk hr⟩
@[step] theorem combine_vartime_spec (b : Slice U128) (w : U128) (h : w.val < 2 ^ b.val.length) :
    bits.combine_vartime b w ⦃ r => blk r = ∑ i ∈ Finset.range b.val.length, bit w.val i • blk b.val[i]! ⦄ := by
  unfold bits.combine_vartime bits.combine_vartime_loop
  refine loop.spec_decr_nat (fun x => x.1.val) (fun x => x.1.val < 2 ^ b.val.length ∧
    blk x.2 + ∑ i ∈ Finset.range b.val.length, bit x.1.val i • blk b.val[i]! = ∑ i ∈ Finset.range b.val.length, bit w.val i • blk b.val[i]!)
    _ _ _ ?_ ⟨h, by simp⟩
  rintro ⟨x, s⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold bits.combine_vartime_loop.body
  split
  · have z : x.val ≠ 0 := by scalar_tac
    simp only [lift, bind_tc_ok]
    step as ⟨t, ht⟩
    obtain ⟨t1, t2, t3⟩ := lowest z (n := 128) x.hBounds
    rw [← ht] at t1 t2 t3
    have t4 : t.val < b.val.length := by
      by_contra c; rw [Nat.testBit_lt_two_pow (h1.trans_le (Nat.pow_le_pow_right two_pos (by omega)))] at t2; cases t2
    have t5 : (UScalar.cast .Usize t).val = t.val := by simp
    step with sget as ⟨y, hy⟩
    step as ⟨z, hz⟩
    have lt : (x &&& z).val < x.val := by rw [UScalar.val_and]; have := @Nat.and_le_right x.val z.val; omega
    refine ⟨by omega, ?_, lt⟩
    rw [← h2, blk_xor, add_assoc, hy, t5, UScalar.val_and, hz]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 t4), ← Finset.add_sum_erase _ _ (Finset.mem_range.2 t4), clear_lowest t2 t3,
      if_pos rfl, zero_smul, zero_add, bit_smul, if_pos t2]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [clear_lowest t2 t3, if_neg (Finset.ne_of_mem_erase hi)]
  · have z : x.val = 0 := by scalar_tac
    simpa [z] using h2
@[step] theorem truncate_spec (w : U128) (n : Usize) (h : n.val < 128) : bits.truncate w n ⦃ r => r.val = w.val % 2 ^ n.val ⦄ := by
  unfold bits.truncate
  step as ⟨x, hx, _⟩
  have : x.val = 2 ^ n.val := by
    rw [hx, size128]; simp only [Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right one_lt_two h)
  have p : 0 < 2 ^ n.val := by positivity
  step as ⟨y, hy⟩
  exact Scalar.and_low (by rw [hy, this])
@[step] theorem inner_product_spec (a b : U128) :
    bits.inner_product a b ⦃ r => (if r then 1 else 0 : F2) = ∑ i ∈ Finset.range 128, bit a.val i * bit b.val i ⦄ := by
  unfold bits.inner_product
  simp only [lift, bind_tc_ok]
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  simp only [← bit_and, ← UScalar.val_and, decide_eq_true_eq, UScalar.eq_equiv, hd, UScalar.ofNatCore_val_eq]
  rw [parity, hc, count_sum]; rfl
@[step] theorem window_spec (w : Slice U128) (a : Usize) (h : a.val / 128 + 1 < w.val.length) :
    bits.window w a ⦃ r => ∀ k < 128, bit r.val k = bit w.val[(a.val + k) / 128]!.val ((a.val + k) % 128) ⦄ := by
  unfold bits.window
  step as ⟨q, hq⟩
  step as ⟨s, hs⟩
  step with sget as ⟨x, hx⟩
  step as ⟨x1, hx1, _⟩
  step as ⟨q1, hq1⟩
  step with sget as ⟨y, hy⟩
  step as ⟨y1, hy1, _⟩
  step as ⟨t, ht⟩
  step as ⟨y2, hy2, _⟩
  intro k hk
  rw [UScalar.val_or, bit_or, hx1, hy2, hy1, size128, bit_shr, bit_shl_mod, bit_shl_mod, ht, hs]
  by_cases c : a.val % 128 + k < 128
  · rw [show (a.val + k) / 128 = q.val by omega, ← hx, show (a.val + k) % 128 = a.val % 128 + k by omega]
    split_ifs <;> first | omega | simp
  · rw [show (a.val + k) / 128 = q1.val by omega, ← hy, bit_high x (by simp; omega), if_pos (by omega), if_pos (by omega),
      show (a.val + k) % 128 = k - (127 - a.val % 128) - 1 by omega]
    simp

theorem transpose_turn {w : Usize} {L : U128} (hw : Width w.val) (hL : Left w.val L.val) (a : Array U128 128#usize) :
    bits.transpose_loop0_loop0 ⟨0#usize, 64#usize⟩ a L w ⦃ r => ∀ i < 128, ∀ j < 128,
      bit r.val[i]!.val j = bit a.val[mix w.val i j]!.val (mix w.val j i) ⦄ := by
  unfold bits.transpose_loop0_loop0
  refine index_loop _ (fun p (r : Array U128 128#usize) => ∀ i < 128, if turn w.val i < p then ∀ j < 128,
    bit r.val[i]!.val j = bit a.val[mix w.val i j]!.val (mix w.val j i) else r.val[i]! = a.val[i]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro p it it' r hp e hr
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := pair_places hw (p := p.val) (by simpa using hp)
    unfold bits.transpose_loop0_loop0.body
    simp only [e, bind_tc_ok, lift]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨u, hu⟩
    rw [hi, hi1] at hu
    rw [← hu] at p3 p4 p5
    step with aget as ⟨x, hx⟩
    step as ⟨x1, hx1, _⟩
    step as ⟨l, hl⟩
    step with aget as ⟨y, hy⟩
    step as ⟨z, hz, _⟩
    step with aget as ⟨x', hx'⟩
    step as ⟨r1, hr1⟩
    step as ⟨l', hl'⟩
    step with aget as ⟨y', hy'⟩
    step as ⟨r2, hr2⟩
    refine ⟨_, rfl, fun k hk => ?_⟩
    have hu' := hr u.val (by omega)
    have hv' := hr (u.val + w.val) (by omega)
    rw [(p4 _).2 (.inl rfl), if_neg (lt_irrefl _)] at hu'
    rw [(p4 _).2 (.inr rfl), if_neg (lt_irrefl _)] at hv'
    have ex : x = a.val[u.val]! := by rw [hx, hu']
    have ey : y = a.val[u.val + w.val]! := by rw [hy, hl, hv']
    have ey' : y' = y := by rw [hy', hr1, hl', hy, hl]; simp_lists
    by_cases c : k = u.val
    · rw [c, (p4 _).2 (.inl rfl), if_pos (by omega)]
      intro j hj
      have : r2.val[u.val]! = x ^^^ z := by rw [hr2, hr1, hx', hx]; simp_lists
      rw [this, UScalar.val_xor, hz, UScalar.val_and, UScalar.val_xor, hx1, size128, (butterfly hw hL _ _ hj).1]
      split
      · rw [((p5 j).1 ‹_›).1, ((p5 j).1 ‹_›).2.1, ex]
      · rw [((p5 j).2 ‹_›).1, ((p5 j).2 ‹_›).2.1, ey]
    · by_cases d : k = u.val + w.val
      · rw [d, (p4 _).2 (.inr rfl), if_pos (by omega)]
        intro j hj
        have : r2.val[u.val + w.val]! = y ^^^ ((x1 ^^^ y) &&& L) := by rw [hr2, ey', ← hl']; simp_lists
        rw [this, UScalar.val_xor, UScalar.val_and, UScalar.val_xor, hx1, (butterfly hw hL _ _ hj).2]
        split
        · rw [((p5 j).1 ‹_›).2.2.1, ((p5 j).1 ‹_›).2.2.2, ex]
        · rw [((p5 j).2 ‹_›).2.2.1, ((p5 j).2 ‹_›).2.2.2, ey]
      · have : r2.val[k]! = r.val[k]! := by rw [hr2, hr1]; simp_lists
        have n : turn w.val k ≠ p.val := fun h => by rcases (p4 k).1 h with h | h <;> contradiction
        rw [this, if_congr (show turn w.val k < p.val + 1 ↔ turn w.val k < p.val by omega) rfl rfl]
        exact hr k hk
  · intro it it' r e hr
    unfold bits.transpose_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun i hi => by simpa [turn_lt hw hi] using hr i hi⟩
@[step] theorem transpose_spec (a : Array U128 128#usize) :
    bits.transpose a ⦃ r => ∀ i < 128, ∀ j < 128, bit r.val[i]!.val j = bit a.val[j]!.val i ⦄ := by
  unfold bits.transpose bits.transpose_loop0
  refine signed_loop _ (fun k (s : Array U128 128#usize × U128) => Left (128 / 2 ^ k) s.2.val ∧ ∀ i < 128, ∀ j < 128,
    bit s.1.val[i]!.val j = bit a.val[took (128 / 2 ^ k) i j]!.val (took (128 / 2 ^ k) j i)) _ _ _ 7 rfl rfl _ ⟨fun j hj => ?a, fun i hi j hj => ?b⟩ ?_ ?_
  case a => rw [show core.num.U128.MAX.val = 2 ^ 128 - 1 by decide +kernel, bit_ones, if_pos hj, if_pos (by omega)]
  case b => rw [show took (128 / 2 ^ 0) i j = i by unfold took; omega, show took (128 / 2 ^ 0) j i = j by unfold took; omega]
  · rintro i k it it' ⟨r, L⟩ hi hk e ⟨h1, h2⟩
    unfold bits.transpose_loop0.body
    simp only [e, bind_tc_ok, lift]
    have : i.val < System.Platform.numBits := by have := System.Platform.numBits_eq; omega
    step as ⟨w, hw, _⟩
    have e1 : w.val = 128 / 2 ^ (k + 1) ∧ 128 / 2 ^ k = 2 * w.val ∧ Width w.val := by
      rw [hw, hi, Int.toNat_natCast]; unfold Width; interval_cases k <;> simp
    have : w.val ≤ 64 := by have := e1.2.2; unfold Width at this; omega
    step as ⟨x, hx, _⟩
    rw [e1.2.1] at h1 h2
    have hL : Left w.val (L ^^^ x).val := by rw [UScalar.val_xor, hx, size128]; exact h1.next e1.2.2
    step with transpose_turn e1.2.2 hL as ⟨r', hr⟩
    refine ⟨_, rfl, e1.1 ▸ hL, fun i hi j hj => ?_⟩
    rw [← e1.1, hr i hi j hj, h2 _ (mix_lt e1.2.2 hi j) _ (mix_lt e1.2.2 hj i), took_mix e1.2.2, took_mix e1.2.2]
  · rintro it it' ⟨r, L⟩ e ⟨-, h⟩
    unfold bits.transpose_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun i hi j hj => ?_⟩
    rw [h i hi j hj, show took (128 / 2 ^ 7) i j = j by unfold took; omega, show took (128 / 2 ^ 7) j i = i by unfold took; omega]
end VrfRefine.AsconVrf
