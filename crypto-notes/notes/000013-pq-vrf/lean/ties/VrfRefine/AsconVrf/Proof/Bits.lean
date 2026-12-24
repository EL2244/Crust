import VrfRefine.AsconVrf.Proof.BitsWords
/-! # Blocks, the field and witness strings -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf bit_xor)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Primitives (el)
open VrfRefine.Vole
open Gadget Shape
open primitives primitives.backend.chosen primitives.field

@[step] theorem block_bits_spec (a : U128) : Block.bits a ⦃ r => r = a ⦄ := by simp [Block.bits]
@[step] theorem block_new_spec (a : U128) : Block.new a ⦃ r => r = a ⦄ := by simp [Block.new]
@[step] theorem block_zero_spec : block.Block.ZERO ⦃ r => r = 0#u128 ⦄ := by simp [block.Block.ZERO, Block.new]
@[step] theorem block_xor_spec (a b : U128) : Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor a b ⦃ r => r = a ^^^ b ⦄ := by
  simp [Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor, Std.lift]
@[step] theorem block_xor_assign_spec (a b : U128) :
    Block.Insts.CoreOpsBitBitXorAssignBlock.bitxor_assign a b ⦃ r => r = a ^^^ b ⦄ := block_xor_spec a b
@[step] theorem block_and_spec (a b : U128) : Block.Insts.CoreOpsBitBitAndBlockBlock.bitand a b ⦃ r => r = a &&& b ⦄ := by
  simp [Block.Insts.CoreOpsBitBitAndBlockBlock.bitand, Std.lift]
@[step] theorem block_load_spec (b : Slice U8) (a n : Usize) (h : n.val ≤ 16) (l : a.val + n.val ≤ b.val.length) :
    block.Block.load b a n ⦃ r => ∀ k, bit r.val k = if k < 8 * n.val then bitAt (bytes b.val) (8 * a.val + k) else 0 ⦄ := by
  unfold block.Block.load
  step as ⟨x, hx⟩
  simpa [Block.new] using hx
@[step] theorem block_to_bytes_spec (a : U128) : block.Block.to_bytes a ⦃ r => bytes r.val = str (blk a) ⦄ := by
  simp only [block.Block.to_bytes, Block.bits, bind_tc_ok, spec_ok]
  rw [u128_to_le, le_pack, str_blk]

theorem el_one : el 1#u128 = 1 := by
  rw [← ofWord_val, ← Gf.ev_poly]; exact (congrArg Gf.ev Vrf.Math.poly_one).trans (map_one _)
@[step] theorem gf_new_spec (a : U128) : Gf128.new a ⦃ r => r = a ⦄ := by simp [Gf128.new, Block.new]
@[step] theorem gf_bits_spec (a : U128) : Gf128.bits a ⦃ r => r = a ⦄ := by simp [Gf128.bits, Block.bits]
@[step] theorem gf_zero_spec : Gf128.ZERO ⦃ r => r = 0#u128 ∧ el r = 0 ⦄ := by simp [Gf128.ZERO, Gf128.new, Block.new]
@[step] theorem gf_one_spec : Gf128.ONE ⦃ r => el r = 1 ⦄ := by simp [Gf128.ONE, Gf128.new, Block.new, el_one]
@[step] theorem gf_add_spec (a b : U128) : Gf128.Insts.CoreOpsArithAddGf128Gf128.add a b ⦃ r => el r = el a + el b ⦄ := by
  unfold Gf128.Insts.CoreOpsArithAddGf128Gf128.add
  step as ⟨x, hx⟩
  rw [hx, el_xor]
@[step] theorem gf_add_assign_spec (a b : U128) :
    Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign a b ⦃ r => el r = el a + el b ⦄ := gf_add_spec a b
@[step] theorem gf_mul_spec (a b : U128) : Gf128.Insts.CoreOpsArithMulGf128Gf128.mul a b ⦃ r => el r = el a * el b ⦄ := by
  unfold Gf128.Insts.CoreOpsArithMulGf128Gf128.mul field_mul
  simp only [bind_assoc_eq, bind_tc_ok]
  step as ⟨x, hx⟩
  exact hx
@[step] theorem gf_mul_bit_spec (a : U128) (b : Bool) :
    Gf128.Insts.CoreOpsArithMulBoolGf128.mul a b ⦃ r => el r = if b then el a else 0 ⦄ := by
  unfold Gf128.Insts.CoreOpsArithMulBoolGf128.mul
  step as ⟨m, hm⟩
  step as ⟨n, hn⟩
  step as ⟨x, hx⟩
  rw [hx, hn, hm]; split <;> simp
@[step] theorem gf_from_spec (b : Bool) : Gf128.Insts.CoreConvertFromBool.from b ⦃ r => el r = if b then 1 else 0 ⦄ := by
  simp only [Gf128.Insts.CoreConvertFromBool.from, Std.lift, bind_tc_ok, Gf128.new, Block.new, spec_ok]
  cases b
  exacts [el_zero, el_one]
@[step] theorem gf_invert_spec (a : U128) : Gf128.invert a ⦃ r => el r = (el a)⁻¹ ⦄ := by
  unfold Gf128.invert
  step as ⟨o, ho⟩
  unfold Gf128.invert_loop
  refine signed_loop _ (fun k (s : U128 × U128) => el s.1 = el a ^ 2 ^ k ∧ el s.2 = el a ^ (2 ^ (k + 1) - 2)) _ _ _ 127 rfl rfl _
    ⟨by simp, by simpa using ho⟩ ?_ ?_
  · rintro i k it it' ⟨x, y⟩ hi hk e ⟨h1, h2⟩
    unfold Gf128.invert_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x', hx⟩
    step as ⟨y', hy⟩
    have e1 : el x' = el a ^ 2 ^ (k + 1) := by rw [hx, h1, ← pow_add, pow_succ, mul_two]
    refine ⟨_, rfl, e1, ?_⟩
    have : 0 < 2 ^ k := by positivity
    rw [hy, h2, e1, ← pow_add]
    congr 1; simp only [pow_succ]; omega
  · rintro it it' ⟨x, y⟩ e ⟨-, h⟩
    unfold Gf128.invert_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h.trans ?_⟩
    by_cases z : el a = 0
    · rw [z, inv_zero, zero_pow (by norm_num)]
    · refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_succ, ← FiniteField.pow_card_sub_one_eq_one _ z, Gf.card]
      norm_num
@[step] theorem gf_dot_spec (a b : Slice U128) (h : a.val.length = b.val.length) :
    Gf128.dot a b ⦃ r => el r = ∑ i ∈ Finset.range a.val.length, el a.val[i]! * el b.val[i]! ⦄ := by
  unfold Gf128.dot
  step
  step as ⟨z, _, hz⟩
  unfold Gf128.dot_loop
  refine index_loop _ (fun k r => el r = ∑ i ∈ Finset.range k, el a.val[i]! * el b.val[i]!) _ _ _ _ (by simp) (by simpa using hz) ?_ ?_
  · intro i it it' r hi e hr
    unfold Gf128.dot_loop.body
    simp only [e, bind_tc_ok]
    step with sget as ⟨x, hx⟩
    step with sget as ⟨y, hy⟩
    step as ⟨m, hm⟩
    step as ⟨t, ht⟩
    exact ⟨_, rfl, by rw [ht, hr, hm, hx, hy, Finset.sum_range_succ]⟩
  · intro it it' r e hr
    unfold Gf128.dot_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

/-! ## Witness strings -/
open ascon.statement
@[step] theorem wit_words_spec : WitnessBits.WORDS ⦃ r => r.val = 7 ⦄ := by
  unfold WitnessBits.WORDS WitnessBits.LEN
  step as ⟨x, hx⟩
  simpa using hx
@[step] theorem wit_add_spec (a b : WitnessBits) : WitnessBits.add a b ⦃ r => ∀ i < 7, r.val[i]! = a.val[i]! ^^^ b.val[i]! ⦄ := by
  unfold WitnessBits.add
  step as ⟨n, hn⟩
  unfold WitnessBits.add_loop
  refine index_loop _ (fun k (s : WitnessBits × WitnessBits) => s.2 = b ∧ ∀ i < 7, s.1.val[i]! = if i < k then a.val[i]! ^^^ b.val[i]! else a.val[i]!)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨r, c⟩ hi e ⟨rfl, hr⟩
    unfold WitnessBits.add_loop.body
    simp only [e, bind_tc_ok, Std.lift]
    step with aget as ⟨x, hx⟩
    step with aget as ⟨y, hy⟩
    step as ⟨t, ht⟩
    refine ⟨_, rfl, rfl, fun j hj => ?_⟩
    by_cases c : j = i.val
    · rw [ht, if_pos (by omega), c, hx, hy, hr _ (by omega), if_neg (by omega)]; simp_lists
    · rw [ht, if_congr (show j < i.val + 1 ↔ j < i.val by omega) rfl rfl, ← hr j hj]; simp_lists
  · rintro it it' ⟨r, c⟩ e ⟨-, hr⟩
    unfold WitnessBits.add_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun i hi => by rw [hr i hi, if_pos (by omega)]⟩
theorem wire_add (x y : Bits Wit) (n : ℕ) : wire (x + y) n = wire x n + wire y n := by unfold wire; split_ifs <;> simp
theorem WitIs.add {a b r : Array U128 7#usize} {x y} (ha : WitIs a x) (hb : WitIs b y) (h : ∀ i < 7, r.val[i]! = a.val[i]! ^^^ b.val[i]!) :
    WitIs r (x + y) := fun n l => by rw [h _ (by omega), UScalar.val_xor, bit_xor, ha n l, hb n l, wire_add]
theorem wit_zero : WitIs WitnessBits.ZERO 0 := fun n l => by
  have : WitnessBits.ZERO.val[n / 128]! = 0#u128 := by
    simp only [WitnessBits.ZERO, Array.repeat_val]; rw [getElem!_pos _ _ (by simp; omega), List.getElem_replicate]
  rw [this]; simp [wire]
@[step] theorem wit_head_spec (a : WitnessBits) {x} (h : WitIs a x) : WitnessBits.head a ⦃ r => blk r = x ∘ .inl ⦄ := by
  unfold WitnessBits.head
  step with aget as ⟨y, hy⟩
  step as ⟨r, hr⟩
  funext i
  have := h i (by omega)
  rw [Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2, wire, dif_pos i.2] at this
  rw [hr, hy]; exact this
@[step] theorem wit_bit_spec (a : WitnessBits) (i : Usize) {x} (h : WitIs a x) (l : i.val < 840) :
    WitnessBits.bit a i ⦃ r => (if r then 1 else 0 : F2) = wire x i.val ⦄ := by
  unfold WitnessBits.bit
  step as ⟨q, hq⟩
  step with aget as ⟨y, hy⟩
  step as ⟨m, hm⟩
  step as ⟨r, hr⟩
  rw [← h _ (by omega), hr, hy, hq, hm]; rfl
@[step] theorem load_tail_spec (b : Slice U8) (a : Usize) (h : a.val + 89 ≤ b.val.length) :
    WitnessBits.load_tail b a ⦃ r => WitIs r (Sum.elim 0 (get (bytes b.val) a.val Fin.val)) ⦄ := by
  have hb : b.val.length ≤ Usize.max := b.property
  unfold WitnessBits.load_tail
  step as ⟨n, hn⟩
  step as ⟨m, hm⟩
  have : WitnessBits.load_tail_loop ⟨1#usize, m⟩ b a (Array.repeat 7#usize 0#u128) ⦃ r => (∀ j, 1 ≤ j → j < m.val →
      ∀ k < 128, bit r.val[j]!.val k = bitAt (bytes b.val) (8 * a.val + 128 * (j - 1) + k)) ∧ r.val[0]! = 0#u128 ⦄ := by
    unfold WitnessBits.load_tail_loop
    refine spec_mono (fill_loop _ (fun j (v : U128) => ∀ k < 128, bit v.val k = bitAt (bytes b.val) (8 * a.val + 128 * (j - 1) + k))
      _ _ _ (by scalar_tac) (by scalar_tac) ?_ ?_) fun r hr => ⟨hr.1, by simpa using hr.2 0 (by simp)⟩
    · intro i it it' x h1 h2 e _ _
      unfold WitnessBits.load_tail_loop.body
      simp only [e, bind_tc_ok]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨v, hv⟩
      step as ⟨y, hy⟩
      refine ⟨v, fun k hk => ?_, by rw [hy]⟩
      rw [hv, if_pos (by omega)]; congr 1; omega
    · intro it it' x e
      unfold WitnessBits.load_tail_loop.body
      simp [e]
  step with this as ⟨r, h1, h0⟩
  step as ⟨c, hc⟩
  step as ⟨v, hv⟩
  step as ⟨n', hn'⟩
  step as ⟨m', hm'⟩
  step as ⟨t, ht⟩
  intro k hk
  unfold wire
  by_cases c0 : k < 128
  · have : t.val[k / 128]! = 0#u128 := by rw [ht, Nat.div_eq_of_lt c0, ← h0]; simp_lists
    simp [this, c0]
  · by_cases c1 : k < 768
    · have : t.val[k / 128]! = r.val[k / 128]! := by rw [ht]; simp_lists
      rw [this, h1 _ (by omega) (by omega) _ (by omega), dif_neg c0, dif_pos (by omega)]
      exact congrArg (bitAt _) (by dsimp only; omega)
    · have : t.val[k / 128]! = v := by rw [ht, show k / 128 = m'.val by omega]; simp_lists
      rw [this, hv, dif_neg c0]
      by_cases c2 : k < 840
      · rw [if_pos (by omega), dif_pos c2]; exact congrArg (bitAt _) (by dsimp only; omega)
      · rw [if_neg (by omega), dif_neg c2]
theorem pack_add (m n : ℕ) (f g : ℕ → F2) (h : ∀ k < 8 * n, g k = f (8 * m + k)) : pack m f ++ pack n g = pack (m + n) f :=
  ext_bitAt (by simp) fun k hk => by
    simp only [List.length_append, length_pack] at hk
    rw [bitAt_append, length_pack, bitAt_pack, bitAt_pack, bitAt_pack, if_pos (show k < 8 * (m + n) by omega)]
    split
    · rfl
    · rw [if_pos (by omega), h _ (by omega)]; congr 1; omega
@[step] theorem store_tail_spec (a : WitnessBits) (v : alloc.vec.Vec U8) {x} (h : WitIs a x) (l : v.val.length + 89 ≤ Usize.max) :
    WitnessBits.store_tail a v ⦃ r => bytes r.val = bytes v.val ++ str (x ∘ .inr) ⦄ := by
  have hw (j k : ℕ) (hj : 1 ≤ j) (hj' : j < 7) (hk : k < 128) : bit a.val[j]!.val k = wire x (128 + (8 * (16 * (j - 1)) + k)) := by
    rw [← h _ (by omega)]; congr 3 <;> omega
  unfold WitnessBits.store_tail
  step as ⟨n, hn⟩
  step as ⟨m, hm⟩
  have : WitnessBits.store_tail_loop ⟨1#usize, m⟩ a v ⦃ c r => c = a ∧ bytes r.val = bytes v.val ++ pack 80 fun k => wire x (128 + k) ⦄ := by
    unfold WitnessBits.store_tail_loop
    refine index_loop _ (fun j (s : WitnessBits × alloc.vec.Vec U8) => 1 ≤ j ∧ s.1 = a ∧
      bytes s.2.val = bytes v.val ++ pack (16 * (j - 1)) fun k => wire x (128 + k)) _ _ _ _ (by scalar_tac) (by simp [pack]) ?_ ?_
    · rintro i it it' ⟨c, r⟩ hi e ⟨h1, rfl, hr⟩
      have hl := congrArg List.length hr
      simp only [bytes_length, List.length_append, length_pack] at hl
      unfold WitnessBits.store_tail_loop.body
      simp only [e, bind_tc_ok]
      step with aget as ⟨y, hy⟩
      step as ⟨t, ht⟩
      refine ⟨_, rfl, by omega, rfl, ?_⟩
      rw [ht, hr, List.append_assoc, pack_add _ _ _ _ fun k hk => by rw [hy]; exact hw _ k h1 (by omega) hk]
      congr 2; omega
    · rintro it it' ⟨c, r⟩ e ⟨-, h1, hr⟩
      unfold WitnessBits.store_tail_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h1, by simpa [hm, hn] using hr⟩
  step with this as ⟨c, r, hc, hr⟩
  have hl := congrArg List.length hr
  simp only [bytes_length, List.length_append, length_pack] at hl
  step as ⟨n', hn'⟩
  step as ⟨m', hm'⟩
  step with aget as ⟨y, hy⟩
  step as ⟨t, ht⟩
  rw [ht, hr, List.append_assoc, pack_add _ _ _ _ fun k hk => by
    rw [hy, hc, show m'.val = 6 by omega]; exact hw 6 k (by omega) (by omega) (by omega)]
  refine congrArg (_ ++ ·) ?_
  refine eq_put Fin.val_injective (by simp) (fun i hi => ?_) fun k hk e => (e ⟨k, by omega⟩ rfl).elim
  rw [bitAt_pack, if_pos (by omega), wire, dif_neg (by omega), dif_pos (by omega)]
  simp
end VrfRefine.AsconVrf
