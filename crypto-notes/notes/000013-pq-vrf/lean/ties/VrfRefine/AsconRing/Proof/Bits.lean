import VrfRefine.AsconRing.Proof.Numbers
/-! # Strings of bits as numbers, in the code -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el)
open Common (Bytes)

open primitives.bits primitives.secret
variable {N : Usize}
theorem or_step (x w s i : ℕ) : (x ||| (w % 2 ^ i) <<< s) ||| (w >>> i % 2) <<< (s + i) = x ||| (w % 2 ^ (i + 1)) <<< s := by
  rw [mod_succ, Nat.shiftLeft_or_distrib, Nat.or_assoc, ← Nat.shiftLeft_add, Nat.add_comm]
theorem or_word (x w s i k : ℕ) : (x ||| (w % 2 ^ i) <<< s) ||| (w >>> i % 2 ^ k) <<< (s + i) = x ||| (w % 2 ^ (i + k)) <<< s := by
  rw [mod_add, Nat.shiftLeft_or_distrib, Nat.or_assoc, ← Nat.shiftLeft_add, Nat.add_comm]
theorem small_shift {b i k : ℕ} (hb : b ≤ 1) (hi : i < k) : b <<< i % 2 ^ k = b <<< i := by
  refine Nat.mod_eq_of_lt ?_
  have := Nat.pow_lt_pow_right one_lt_two hi
  interval_cases b <;> simp [Nat.one_shiftLeft, this]
@[step] theorem zero_spec (N : Usize) : primitives.bits.Bits.zero N ⦃ r => words r.val = 0 ⦄ := by
  simp [primitives.bits.Bits.zero]
@[step] theorem get_spec (a : Array U64 N) (p : Usize) (h : p.val < 64 * N.val) :
    primitives.bits.Bits.get a p ⦃ r => r.val = ((words a.val).testBit p.val).toNat ⦄ := by
  unfold primitives.bits.Bits.get
  step as ⟨i, hi⟩
  step as ⟨x, hx⟩
  step as ⟨j, hj⟩
  step as ⟨y, hy, _⟩
  rw [testBit_words, ← shift_mod_two, ← hi, ← hj, getElem!_pos _ _ (by scalar_tac), ← hx, ← hy]
  exact and_low (k := 1) rfl
@[step] theorem range_spec (a : Array U64 N) (s n : Usize) (h : s.val + n.val ≤ 64 * N.val) (h' : s.val + n.val ≤ Usize.max)
    (hn : n.val ≤ 64) : primitives.bits.Bits.range a s n ⦃ r => r.val = words a.val >>> s.val % 2 ^ n.val ⦄ := by
  unfold primitives.bits.Bits.range primitives.bits.Bits.range_loop
  refine index_loop _ (fun k (w : U64) => w.val = words a.val >>> s.val % 2 ^ k) _ _ _ _ (by simp) (by simp [Nat.mod_one]) ?_ ?_
  · intro i it it' w hi e hw
    simp only [primitives.bits.Bits.range_loop.body, e, bind_tc_ok, lift]
    step as ⟨p, hp⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc, _⟩
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, hw, hc, mod_succ, ← Nat.shiftRight_add, shift_mod_two, ← hp, ← hb, U64.size_eq]
    exact congrArg _ (small_shift (k := 64) (hb ▸ Bool.toNat_le _) (by omega))
  · intro it it' w e hw
    simp only [primitives.bits.Bits.range_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hw⟩
@[step] theorem put_spec (a : Array U64 N) (s n : Usize) (w : U64) (h : s.val + n.val ≤ 64 * N.val) (h' : s.val + n.val ≤ Usize.max)
    (hn : n.val ≤ 64) : primitives.bits.Bits.put a s n w ⦃ r => words r.val = words a.val ||| (w.val % 2 ^ n.val) <<< s.val ⦄ := by
  unfold primitives.bits.Bits.put primitives.bits.Bits.put_loop
  refine index_loop _ (fun k (x : Array U64 N) => words x.val = words a.val ||| (w.val % 2 ^ k) <<< s.val) _ _ _ _ (by simp)
    (by simp [Nat.mod_one]) ?_ ?_
  · intro i it it' x hi e hx
    simp only [primitives.bits.Bits.put_loop.body, e, bind_tc_ok, lift]
    step as ⟨b, hb, _⟩
    step as ⟨p, hp⟩
    step as ⟨r, hr⟩
    step as ⟨c, hc, _⟩
    step as ⟨p', hp'⟩
    step as ⟨q, hq⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    refine ⟨_, rfl, ?_⟩
    have hb' : (b &&& 1#u64).val = w.val >>> i.val % 2 := hb ▸ and_low (k := 1) rfl
    rw [← or_step, ← hx, hz, Array.set_val_eq, hq, hp']
    refine digits_set (ty := .U64) (by simp; omega) (by omega) ?_
    rw [UScalar.val_or, hc, hb', U64.size_eq, hr, hp, hy, ← getElem!_pos, hq, hp']
    exact congrArg _ (small_shift (k := 64) (by omega) (by omega))
  · intro it it' w e hw
    simp only [primitives.bits.Bits.put_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hw⟩
@[step] theorem xor_assign_spec (a b : Array U64 N) : primitives.bits.Bits.xor_assign a b ⦃ r => words r.val = words a.val ^^^ words b.val ⦄ := by
  unfold primitives.bits.Bits.xor_assign primitives.bits.Bits.xor_assign_loop
  refine index_loop _ (fun k (x : Array U64 N × Array U64 N) => x.2 = b ∧
    ∀ j, x.1.val[j]!.val = if j < k then a.val[j]!.val ^^^ b.val[j]!.val else a.val[j]!.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨x, _⟩ hi e ⟨rfl, hx⟩
    simp only [primitives.bits.Bits.xor_assign_loop.body, e, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨z, hz⟩
    refine ⟨_, rfl, rfl, fun j => ?_⟩
    have := hx j
    by_cases c : j = i.val
    · subst c; simp_all
    · rw [hz, Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), ← List.getElem!_eq_getElem?_getD, this]
      exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨x, _⟩ e ⟨rfl, hx⟩
    simp only [primitives.bits.Bits.xor_assign_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, Nat.eq_of_testBit_eq fun j => ?_⟩
    rw [Nat.testBit_xor, testBit_words, testBit_words, testBit_words, hx]
    split
    · exact Nat.testBit_xor ..
    · rw [getElem!_neg (Array.val _) _ (by simp; omega), getElem!_neg (Array.val _) _ (by simp; omega)]; simp
theorem parity (x n : ℕ) : bit (((List.range n).filter x.testBit).length % 2) 0 = ∑ j ∈ range n, bit x j := by
  induction n with
  | zero => simp [bit]
  | succ n ih =>
    rw [sum_range_succ, ← ih, List.range_succ, List.filter_append, List.length_append]
    generalize ((List.range n).filter x.testBit).length = m
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> cases c : x.testBit n <;> simp [bit, c, Nat.add_mod, h]
    rfl
theorem bit_and (a b i : ℕ) : bit (a &&& b) i = bit a i * bit b i := by
  unfold bit; rw [Nat.testBit_and]; cases a.testBit i <;> cases b.testBit i <;> simp
@[step] theorem apply_form_spec (f x : U128) :
    apply_form f x ⦃ r => r.val ≤ 1 ∧ bit r.val 0 = ∑ j ∈ range 128, bit f.val j * bit x.val j ⦄ := by
  unfold apply_form
  simp only [lift, bind_tc_ok]
  step as ⟨c, hc⟩
  have e : (UScalar.cast .U64 (c &&& 1#u32)).val = c.val % 2 := (U32.cast_U64_val_eq _).trans (and_low (k := 1) rfl)
  rw [e, hc, parity]
  exact ⟨by omega, sum_congr rfl fun j _ => bit_and ..⟩
@[step] theorem read_spec (b : Slice U8) (s n : Usize) (h : s.val + n.val ≤ 8 * b.val.length) (h' : s.val + n.val ≤ Usize.max)
    (hn : n.val ≤ 64) : primitives.bits.read b s n ⦃ r => r.val = bnum b.val >>> s.val % 2 ^ n.val ⦄ := by
  unfold primitives.bits.read primitives.bits.read_loop
  refine index_loop _ (fun k (w : U64) => w.val = bnum b.val >>> s.val % 2 ^ k) _ _ _ _ (by simp) (by simp [Nat.mod_one]) ?_ ?_
  · intro i it it' w hi e hw
    simp only [primitives.bits.read_loop.body, e, bind_tc_ok, lift]
    step as ⟨p', hp'⟩
    step as ⟨q, hq⟩
    step as ⟨y, hy⟩
    step as ⟨p, hp⟩
    step as ⟨r, hr⟩
    step as ⟨z, hz, _⟩
    step as ⟨c, hc, _⟩
    refine ⟨_, rfl, ?_⟩
    have e : (UScalar.cast .U64 (z &&& 1#u8)).val = z.val % 2 := (U8.cast_U64_val_eq _).trans (and_low (k := 1) rfl)
    rw [UScalar.val_or, hw, hc, mod_succ, ← Nat.shiftRight_add, shift_mod_two, testBit_bnum, ← shift_mod_two, U64.size_eq, e,
      hz, hr, hp, hy, ← getElem!_pos, hq, hp']
    exact congrArg _ (small_shift (k := 64) (by omega) (by omega))
  · intro it it' w e hw
    simp only [primitives.bits.read_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hw⟩
@[step] theorem write_spec (b : Slice U8) (s n : Usize) (w : U64) (h : s.val + n.val ≤ 8 * b.val.length)
    (h' : s.val + n.val ≤ Usize.max) (hn : n.val ≤ 64) : write b s n w ⦃ r => r.val.length = b.val.length ∧
      bnum r.val = bnum b.val ||| (w.val % 2 ^ n.val) <<< s.val ⦄ := by
  unfold write write_loop
  refine index_loop _ (fun k (x : Slice U8) => x.val.length = b.val.length ∧
    bnum x.val = bnum b.val ||| (w.val % 2 ^ k) <<< s.val) _ _ _ _ (by simp) (by simp [Nat.mod_one]) ?_ ?_
  · rintro i it it' x hi e ⟨hl, hx⟩
    simp only [write_loop.body, e, bind_tc_ok, lift]
    step as ⟨u, hu, _⟩
    step as ⟨p, hp⟩
    step as ⟨r, hr⟩
    step as ⟨c, hc, _⟩
    step as ⟨p', hp'⟩
    step as ⟨q, hq⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    refine ⟨_, rfl, by simp [hz, hl], ?_⟩
    have hb : (u &&& 1#u64).val = w.val >>> i.val % 2 := hu ▸ and_low (k := 1) rfl
    have hb' : (UScalar.cast .U8 (u &&& 1#u64)).val = w.val >>> i.val % 2 := by
      rw [UScalar.cast_val_eq, hb]; exact Nat.mod_eq_of_lt (by simp; omega)
    rw [← or_step, ← hx, hz, Slice.set_val_eq, hq, hp', bnum_eq, bnum_eq]
    refine digits_set (ty := .U8) (by simp; omega) (by omega) ?_
    rw [UScalar.val_or, hc, hb', U8.size_eq, hr, hp, hy, ← getElem!_pos, hq, hp']
    exact congrArg _ (small_shift (k := 8) (by omega) (by omega))
  · intro it it' w e hw
    simp only [write_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hw⟩
@[step] theorem read_words_spec (N : Usize) (b : Slice U8) (s : Usize) (h : s.val + 64 * N.val ≤ 8 * b.val.length)
    (h' : s.val + 64 * N.val ≤ Usize.max) : read_words N b s ⦃ r => words r.val = bnum b.val >>> s.val % 2 ^ (64 * N.val) ⦄ := by
  unfold read_words read_words_loop
  refine spec_mono (fill_loop _ (fun j (x : U64) => x.val = bnum b.val >>> s.val >>> (64 * j) % 2 ^ 64) _ _ _ (by simp) le_rfl ?_ ?_) ?_
  · intro i it it' x _ hi e _ _
    simp only [read_words_loop.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    exact ⟨y, by rw [hy, hq, hp, Nat.shiftRight_add], by rw [hz]⟩
  · intro it it' w e
    simp only [read_words_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rintro r ⟨hr, -⟩
    simpa [words_eq] using digits_of (ty := .U64) (l := r.val) fun q hq => hr q (by simp) (by simpa using hq)
@[step] theorem write_words_spec (b : Slice U8) (s : Usize) (w : Slice U64) (h : s.val + 64 * w.val.length ≤ 8 * b.val.length)
    (h' : s.val + 64 * w.val.length ≤ Usize.max) : write_words b s w ⦃ r => r.val.length = b.val.length ∧
      bnum r.val = bnum b.val ||| words w.val <<< s.val ⦄ := by
  unfold write_words write_words_loop
  refine index_loop _ (fun k (x : Slice U8) => x.val.length = b.val.length ∧
    bnum x.val = bnum b.val ||| (words w.val % 2 ^ (64 * k)) <<< s.val) _ _ _ _ (by simp) (by simp [Nat.mod_one]) ?_ ?_
  · rintro i it it' x hi e ⟨hl, hx⟩
    simp only [write_words_loop.body, e, bind_tc_ok]
    rw [Slice.len_val] at hi
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz, hz'⟩
    refine ⟨_, rfl, hz.trans hl, ?_⟩
    rw [hz', hx, hq, hp, hy, ← getElem!_pos, digits_at, Nat.mul_succ, ← or_word]
    congr 2; exact Nat.mod_mod _ _
  · intro it it' x e hw
    simp only [write_words_loop.body, e, bind_tc_ok]
    rw [Slice.len_val, Nat.mod_eq_of_lt (words_lt _)] at hw
    exact (spec_ok _).2 ⟨_, rfl, hw⟩
@[step] theorem read_block_spec (b : Slice U8) (s : Usize) (h : s.val + 128 ≤ 8 * b.val.length) (h' : s.val + 128 ≤ Usize.max) :
    read_block b s ⦃ r => r.val = bnum b.val >>> s.val % 2 ^ 128 ∧ r.bv = word (bnum b.val) s.val 128 ⦄ := by
  unfold read_block
  simp only [lift, bind_tc_ok]
  step as ⟨x, hx⟩
  step as ⟨p, hp⟩
  step as ⟨y, hy⟩
  step as ⟨z, hz, _⟩
  have e : (UScalar.cast .U128 x ||| z).val = bnum b.val >>> s.val % 2 ^ 128 := by
    rw [UScalar.val_or, hz, U64.cast_U128_val_eq, U64.cast_U128_val_eq, mod_add _ 64 64, ← Nat.shiftRight_add, ← hp]
    rw [← hx, ← hy]
    exact congrArg _ (Nat.mod_eq_of_lt (by simp [Nat.shiftLeft_eq, U128.size, U128.numBits]; scalar_tac))
  exact ⟨e, BitVec.eq_of_toNat_eq e⟩
@[step] theorem write_block_spec (b : Slice U8) (s : Usize) (x : U128) (h : s.val + 128 ≤ 8 * b.val.length)
    (h' : s.val + 128 ≤ Usize.max) : write_block b s x ⦃ r => r.val.length = b.val.length ∧
      bnum r.val = bnum b.val ||| x.val <<< s.val ⦄ := by
  unfold write_block
  simp only [lift, bind_tc_ok]
  step as ⟨u, hu, hu'⟩
  step as ⟨p, hp⟩
  step as ⟨y, hy, _⟩
  step as ⟨z, hz, hz'⟩
  refine ⟨hz.trans hu, ?_⟩
  rw [hz', hu', hp, UScalar.cast_val_eq, UScalar.cast_val_eq, hy]
  have := or_word (bnum b.val) x.val s.val 64 64
  rw [Nat.mod_eq_of_lt (a := x.val) (b := 2 ^ (64 + 64)) x.hBounds] at this
  simpa using this
@[step] theorem mask_spec (b : U64) (h : b.val ≤ 1) : primitives.secret.mask b ⦃ r => Mask r (b.val = 1) ⦄ := by
  unfold primitives.secret.mask
  simp only [lift, bind_tc_ok]
  step as ⟨x, hx⟩
  exact hx ▸ mask_of_neg rfl (by split <;> omega)
@[step] theorem equal_mask_spec (a b : Array U64 N) : equal_mask a b ⦃ r => Mask r (a = b) ⦄ := by
  have l : equal_mask_loop ⟨0#usize, N⟩ a b 0#u64 ⦃ d => d.val = 0 ↔ a = b ⦄ := by
    unfold equal_mask_loop
    refine index_loop _ (fun k (d : U64) => d.val = 0 ↔ ∀ j < k, a.val[j]! = b.val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' x hi e hx
      simp only [equal_mask_loop.body, e, bind_tc_ok, lift]
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      refine ⟨_, rfl, ?_⟩
      rw [UScalar.val_or, Nat.or_eq_zero_iff, hx, UScalar.val_xor, Nat.xor_eq_zero_iff, Nat.forall_lt_succ_right, hu, hv,
        ← getElem!_pos, ← getElem!_pos, ← UScalar.eq_equiv]
    · intro it it' x e hx
      simp only [equal_mask_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, hx.trans ⟨fun h => ?_, fun h _ _ => by rw [h]⟩⟩
      refine Aeneas.Std.Array.ext _ _ (List.ext_getElem (by simp) fun j h1 h2 => ?_)
      rw [← getElem!_pos, ← getElem!_pos, h j (by simpa using h1)]
  unfold equal_mask
  simp only [lift, bind_tc_ok]
  step with l as ⟨d, hd⟩
  step as ⟨t, ht, _⟩
  have e : t.val = if d.val = 0 then 0 else 1 := by
    have := d.hBounds
    rw [ht, UScalar.val_or, Nat.shiftRight_or_distrib, core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, size_eq]
    simp only [Nat.shiftRight_eq_div_pow, UScalarTy.numBits, show (0#u64).val = 0 from rfl] at *
    split
    · simp [*]
    · by_cases c : d.val < 2 ^ 63
      · rw [Nat.div_eq_of_lt c, Nat.zero_or]; omega
      · rw [show d.val / 2 ^ 63 = 1 by omega]
        rcases show (0 + (2 ^ 64 - d.val)) % 2 ^ 64 / 2 ^ 63 = 0 ∨ (0 + (2 ^ 64 - d.val)) % 2 ^ 64 / 2 ^ 63 = 1 by omega
          with h | h <;> rw [h] <;> rfl
  step with mask_spec t (by rw [e]; split <;> omega) as ⟨m, hm⟩
  exact hm.not.congr (by rw [e, ← hd]; split <;> omega)
@[step] theorem filled_spec {T : Type} (i : core.marker.Copy T) (j : core.default.Default T) (x : T) (n : Usize)
    (h : i.cloneInst.clone x = ok x) : SecretBuffer.filled i j x n ⦃ r => r.val = List.replicate n.val x ⦄ := by
  unfold SecretBuffer.filled
  step as ⟨v, hv⟩
  exact hv
end VrfRefine.AsconRing
