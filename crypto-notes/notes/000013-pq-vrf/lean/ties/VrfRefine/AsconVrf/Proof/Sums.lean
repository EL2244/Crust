import VrfRefine.AsconVrf.Proof.Tree
import VrfRefine.Vole.Cut
/-! # Sums by index bits, and shares -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Vole Gadget Shape
open lean lean.vole Finset
namespace Seeds
variable {s : Size}
instance : Inhabited IndexedSums := ⟨⟨default, alloc.vec.Vec.new _⟩⟩
theorem BATCH_val : BATCH.val = 64 := by simp [BATCH]
/-- The sums hold the first B batches of f. -/
def SumsIs (x : IndexedSums) (f : ℕ → Blk) (B : ℕ) : Prop :=
  (∀ i < 64, blk x.by_position.val[i]! = ∑ b ∈ range B, f (64 * b + i)) ∧
    Are x.by_batch.val B fun b y => blk y = ∑ i ∈ range 64, f (64 * b + i)
theorem sums_new (f) : IndexedSums.new ⦃ x => SumsIs x f 0 ⦄ := by
  unfold IndexedSums.new
  step as ⟨z, hz⟩
  exact ⟨fun i hi => by rw [Array.repeat_val, get_replicate (n := (64#usize).val) _ hi, hz, VrfRefine.AsconVrf.blk_zero]; rfl, .nil⟩
theorem sums_push {x f B} (h : SumsIs x f B) (a : Array U128 64#usize) (ha : ∀ i < 64, blk a.val[i]! = f (64 * B + i)) (hB : B < 2 ^ 20) :
    x.push a ⦃ y => SumsIs y f (B + 1) ⦄ := by
  unfold IndexedSums.push IndexedSums.push_loop
  step as ⟨z, hz⟩
  refine spec_bind (index_loop _ (fun k (y : IndexedSums × U128) => y.1.by_batch = x.by_batch ∧ blk y.2 = ∑ i ∈ range k, f (64 * B + i) ∧
    ∀ i < 64, blk y.1.by_position.val[i]! = blk x.by_position.val[i]! + if i < k then f (64 * B + i) else 0)
    (fun y => y.1.by_batch = x.by_batch ∧ blk y.2 = ∑ i ∈ range 64, f (64 * B + i) ∧
      ∀ i < 64, blk y.1.by_position.val[i]! = blk x.by_position.val[i]! + f (64 * B + i)) _ _ _ (by simp) (by simp [hz, VrfRefine.AsconVrf.blk_zero]) ?_ ?_) ?_
  · rintro i it it' ⟨y, w⟩ hi e ⟨c1, c2, c3⟩
    simp only [IndexedSums.push_loop.body, e, bind_tc_ok] at c1 c2 c3 ⊢
    rw [BATCH_val] at hi
    step as ⟨u, bk, hu, hk⟩; step as ⟨v, hv⟩; step as ⟨r, hr⟩; step as ⟨v', hv'⟩; step as ⟨w', hw⟩
    have e1 := ha _ hi
    have e2 := c3 _ hi
    rw [getElem!_pos _ _ (by simpa using hi)] at e1 e2
    refine ⟨_, rfl, c1, by rw [sum_range_succ, hw, blk_xor, c2, hv', e1], fun j hj => ?_⟩
    simp only [hk, Array.set_val_eq]
    rw [get_set _ _ _ _ (by simpa using hi)]
    split
    · subst j; simp [hr, hu, hv, e1, e2]
    · rw [c3 j hj]; congr 1; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨y, w⟩ e ⟨c1, c2, c3⟩
    simp only [IndexedSums.push_loop.body, e, bind_tc_ok]
    rw [BATCH_val] at c2 c3
    exact (spec_ok _).2 ⟨_, rfl, c1, c2, fun i hi => by simpa [hi] using c3 i hi⟩
  · rintro ⟨y, w⟩ ⟨c1, c2, c3⟩
    have := usize_big
    simp only at c1 c2 c3
    have : y.by_batch.val.length = B := c1 ▸ h.2.1
    step as ⟨v, hv⟩
    exact ⟨fun i hi => by rw [c3 i hi, h.1 i hi, sum_range_succ], by rw [hv, c1]; exact h.2.snoc c2⟩
theorem sums_total {x f B} (h : SumsIs x f B) : x.total ⦃ y => blk y = ∑ j ∈ range (64 * B), f j ⦄ := by
  unfold IndexedSums.total IndexedSums.total_loop
  step as ⟨z, hz⟩
  refine spec_mono (sum_loop _ blk (fun i => blk x.by_position.val[i]!) _ _ ?_ ?_) fun r hr => ?_
  · intro i it it' y hi e
    simp only [IndexedSums.total_loop.body, e, bind_tc_ok]
    rw [BATCH_val] at hi
    step as ⟨u, hu⟩; step as ⟨v, hv⟩
    exact ⟨_, by rw [hv, blk_xor, hu, getElem!_pos x.by_position.val], rfl⟩
  · intro it it' y e; simp [IndexedSums.total_loop.body, e]
  · rw [hr, hz, VrfRefine.AsconVrf.blk_zero, zero_add, BATCH_val, sum_batches, sum_comm]; exact sum_congr rfl fun i hi => h.1 i (mem_range.1 hi)
theorem sum_bit (x : Slice U128) (t : Usize) (h : t.val < 32) :
    sum_with_index_bit x t ⦃ y => blk y = ∑ j ∈ range x.val.length, bit j t.val • blk x.val[j]! ⦄ := by
  unfold sum_with_index_bit sum_with_index_bit_loop
  have := numBits_big
  step as ⟨z, hz⟩
  refine spec_mono (sum_loop _ blk (fun i => bit i t.val • blk x.val[i]!) _ _ ?_ ?_) fun r hr => by simpa [hz, VrfRefine.AsconVrf.blk_zero] using hr
  · intro i it it' y hi e
    simp only [sum_with_index_bit_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩; step as ⟨v, hv⟩
    rw [UScalar.val_and, hu] at hv
    rw [bit, Nat.testBit, Nat.and_comm]
    split
    · have : v.val = 1 := by scalar_tac
      step as ⟨a, ha⟩; step as ⟨b, hb⟩
      exact ⟨_, by rw [hb, blk_xor, ha, getElem!_pos x.val _ (by simpa using hi), show _ &&& 1 = 1 from hv ▸ this]; simp, rfl⟩
    · have : v.val ≠ 1 := by scalar_tac
      have : i.val >>> t.val &&& 1 = 0 := by
        have : v.val = i.val >>> t.val % 2 := hv.trans (Nat.and_one_is_mod _)
        rw [Nat.and_one_is_mod]; omega
      exact (spec_ok _).2 ⟨_, by simp [this], rfl⟩
  · intro it it' y e; simp [sum_with_index_bit_loop.body, e]
theorem sums_bit {x f B} (h : SumsIs x f B) (t : Usize) (ht : t.val < 32) :
    x.with_index_bit t ⦃ y => blk y = ∑ j ∈ range (64 * B), bit j t.val • f j ⦄ := by
  unfold IndexedSums.with_index_bit
  have b : BATCH_BITS.val = 6 := by simp [BATCH_BITS]
  split
  · step as ⟨a, ha⟩
    refine spec_mono (sum_bit a t ht) fun y hy => ?_
    rw [hy, ← sum_by_place f B (by scalar_tac), show a.val = x.by_position.val by simp [ha], x.by_position.property]
    exact sum_congr rfl fun i hi => by rw [h.1 i (mem_range.1 hi)]
  · step as ⟨u, hu⟩
    refine spec_mono (sum_bit _ u (by omega)) fun y hy => ?_
    rw [hy, ← sum_by_batch f B (by scalar_tac), deref_val, h.2.1, hu, b]
    exact sum_congr rfl fun i hi => by rw [h.2.2 i (mem_range.1 hi)]

/-! ## Shares -/
theorem masks_spec : lean.MASKS ⦃ r => r.val = 12 ⦄ := by
  unfold lean.MASKS lean.DEGREE_MASKS ascon.constraints.DEGREE lean.LINES; step*
theorem words_spec : ascon.statement.WitnessBits.WORDS ⦃ r => r.val = 7 ⦄ := by
  unfold ascon.statement.WitnessBits.WORDS ascon.statement.WitnessBits.LEN; step*
theorem tail_spec : ascon.statement.WitnessBits.TAIL_BYTES ⦃ r => r.val = 89 ⦄ := by
  unfold ascon.statement.WitnessBits.TAIL_BYTES ascon.statement.WitnessBits.LEN primitives.block.Block.BYTES; step*
theorem bit_xor (a b t : ℕ) : bit (a ^^^ b) t = bit a t + bit b t := by
  simp only [bit, Nat.testBit_xor]; cases a.testBit t <;> cases b.testBit t <;> rfl
theorem share_add {a b : Share} {i x y} (ha : ShareIs s a i x) (hb : ShareIs s b i y) : a.add b ⦃ r => ShareIs s r i (x + y) ⦄ := by
  unfold Share.add Share.add_loop
  step as ⟨w, hw⟩
  step with masks_spec as ⟨n, hn⟩
  refine spec_bind (fill_loop _ (fun j (v : U32) => v = a.masks.val[j]! ^^^ b.masks.val[j]!) _ _ _ (by simp) (by simp [hn]) ?_ ?_)
    fun r hr => (spec_ok _).2 ⟨ha.1.add hb.1 hw, fun m t => ?_⟩
  · intro j it it' z _ hj e _ c
    simp only [Share.add_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨u, hu⟩; step as ⟨v, hv⟩; step as ⟨z', hz⟩
    rw [hz, ← c j.val (.inr le_rfl), hu, hv, getElem!_pos z.val, getElem!_pos b.masks.val]
  · intro it it' z e; simp [Share.add_loop.body, e]
  · rw [hr.1 _ (Nat.zero_le _) (hn ▸ mno_lt s _ m), UScalar.val_xor, bit_xor, ha.2, hb.2]
    split
    · rfl
    · exact add_zero _
theorem share_add_if {a b : Share} {i x y} (ha : ShareIs s a i x) (hb : ShareIs s b i y) (c : Bool) :
    (if c then a.add b else ok a) ⦃ r => ShareIs s r i (x + (if c then 1 else 0 : F2) • y) ⦄ := by
  cases c
  · exact (spec_ok _).2 (by rwa [if_neg (by simp), zero_smul, add_zero])
  · exact spec_mono (share_add ha hb) fun _ h => by rwa [if_pos rfl, one_smul]
theorem window_flow (a : Array U128 11#usize) {w : ℕ → Blk} (h : ∀ n < 11, blk a.val[n]! = w n) (k : Usize) (hk : k.val < 1280) :
    primitives.bits.window a.to_slice k ⦃ r => ∀ j < 128, bit r.val j = flow w (k.val + j) ⦄ :=
  spec_mono (window_spec _ k (by simp; omega)) fun r hr j hj => by rw [hr j hj, flow, ← h _ (by omega), to_slice_val]; rfl
theorem parse_spec (x : LeafHash) {i : Fin s.τ} (hc : x.commitment_bytes.val = s.c) (hd : x.depth.val = s.G.n i + 1)
    (a : Array U128 11#usize) {w : ℕ → Blk} (h : ∀ n < 11, blk a.val[n]! = w n) : x.parse a ⦃ r => ShareIs s r i (cut (PP s) i w) ⦄ := by
  obtain ⟨-, -, -, -, -, b0, -, b⟩ := Size.bounds s (Slice U8)
  obtain ⟨-, b1, -⟩ := b i
  have := usize_big
  have len : ascon.statement.WitnessBits.LEN.val = 840 := by simp [ascon.statement.WitnessBits.LEN]
  unfold LeafHash.parse LeafHash.parse_loop0 LeafHash.parse_loop1
  step as ⟨c, c1⟩; step as ⟨tl, c2⟩; step as ⟨u, hu⟩
  step with words_spec as ⟨n, hn⟩
  refine spec_bind (fill_loop _ (fun j (v : U128) => ∀ k < 128, bit v.val k = flow w (tl.val + 128 * (j - 1) + k)) _ _ _
    (by simp [hn]) (by simp [hn]) ?_ ?_) fun r ⟨r1, r2⟩ => ?_
  · intro j it it' z h1 hj e _ _
    simp only [LeafHash.parse_loop0.body, e, bind_tc_ok, Std.lift]
    step as ⟨u, hu⟩; step as ⟨v, hv⟩; step as ⟨k, hk⟩
    step with window_flow a h as ⟨y, hy⟩
    step as ⟨z', hz⟩
    exact ⟨_, by rwa [hk, hv, hu] at hy, by rw [hz]⟩
  · intro it it' z e; simp [LeafHash.parse_loop0.body, e]
  step with words_spec as ⟨n', hn'⟩
  step as ⟨l, hl⟩; step as ⟨y, hy⟩; step as ⟨q, hq⟩; step as ⟨y', hy'⟩; step as ⟨r', hr'⟩
  step with masks_spec as ⟨m, hm⟩
  refine spec_bind (fill_loop _ (fun j (v : U32) => ∀ k, bit v.val k =
    if k < s.G.n i + 1 then flow w (tl.val + 712 + j * (s.G.n i + 1) + k) else 0) _ _ _ (by simp) (by simp [hm]) ?_ ?_)
    fun g ⟨g1, _⟩ => (spec_ok _).2 ⟨fun k hk => ?_, fun m t => ?_⟩
  · intro j it it' z _ hj e _ _
    simp only [LeafHash.parse_loop1.body, e, bind_tc_ok, Std.lift]
    have : j.val * x.depth.val ≤ 11 * 16 := Nat.mul_le_mul (by omega) (by omega)
    step with tail_spec as ⟨u, hu⟩
    step as ⟨u1, hu1⟩; step as ⟨u2, hu2⟩; step as ⟨u3, hu3⟩; step as ⟨k, hk⟩
    step with window_flow a h as ⟨y, hy⟩
    step as ⟨v, hv⟩; step as ⟨z', hz⟩
    refine ⟨_, fun k' => ?_, by rw [hz]⟩
    have lt : v.val < 2 ^ x.depth.val := hv ▸ Nat.mod_lt _ (by positivity)
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show x.depth.val ≤ 16 by omega)
    rw [show (UScalar.cast .U32 v).val = v.val by scalar_tac, ← hd]
    split
    · rw [hv, bit_mod_of_lt ‹_›, hy _ (by omega), hk, hu2, hu3, hu1, hu]
    · exact Vrf.Math.bit_of_lt lt (by omega)
  · intro it it' z e; simp [LeafHash.parse_loop1.body, e]
  · have l6 : l.val = 6 := by omega
    show bit r'.val[k / 128]!.val _ = _
    rw [hr', Array.set_val_eq, get_set _ _ _ _ (by simp [l6]), wire]
    rw [← getElem!_pos] at hu hy
    split_ifs with d1 d2 d3 d2 d3
    · omega
    · rw [hy', bit_mod_of_lt (by omega), hy, r1 _ (by simp; omega) (by omega) _ (by omega)]
      exact congrArg (flow w) (by show _ = 128 + (8 * s.c + (k - 128)); omega)
    · rw [hy']; exact Vrf.Math.bit_of_lt (Nat.mod_lt _ (by positivity)) (by omega)
    · rw [r2 _ (.inl (by simp; omega)), show k / 128 = 0 by omega, Nat.mod_eq_of_lt d2, Array.repeat_val, get_replicate _ (by simp), hu]
      exact congrFun (h 0 (by omega)) ⟨k, d2⟩
    · rw [r1 _ (by simp; omega) (by omega) _ (by omega)]
      exact congrArg (flow w) (by show _ = 128 + (8 * s.c + (k - 128)); omega)
    · omega
  · rw [g1 _ (Nat.zero_le _) (hm ▸ mno_lt s _ m)]
    split
    · exact congrArg (flow w) (by show _ = 128 + (8 * s.c + 712 + mno _ m * (s.G.n i + 1) + t); omega)
    · rfl
end Seeds
end VrfRefine.AsconVrf
