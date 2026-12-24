import VrfRefine.AsconVrf.Proof.Sums
/-! # The expansion of the leaves -/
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
variable {s : Size} {H : Tables s} {p : lean.params.Params} {i : Fin s.τ}
theorem blocks_eq (i : Fin s.τ) : Cipher.blocks (PP s) i = (8 * s.c + 712 + 12 * (s.G.n i + 1) + 127) / 128 := rfl
/-- The sums of the N columns of f over B batches. The other columns are zero. -/
def AllSums (l : List IndexedSums) (N : ℕ) (f : ℕ → ℕ → Blk) (B : ℕ) : Prop := Are l N fun n x => SumsIs x (f · n) B
section
variable (x : LeafHash) (hc : x.commitment_bytes.val = s.c) (hd : x.depth.val = s.G.n i + 1) (l : Slice IndexedSums)
  {N B : ℕ} {f : ℕ → ℕ → Blk} (h : AllSums l.val N f B) (hN : N ≤ 11) (hf : ∀ j n, N ≤ n → f j n = 0)
include hc hd h hN hf
theorem row_spec (t : Usize) (ht : t.val < 32) :
    x.row l t ⦃ r => ShareIs s r i (∑ j ∈ range (64 * B), bit j t.val • cut (PP s) i (f j)) ⦄ := by
  unfold LeafHash.row LeafHash.row_loop
  have e : l.len.val = N := by simpa using h.1
  refine spec_bind (fill_loop _ (fun n (v : U128) => blk v = ∑ j ∈ range (64 * B), bit j t.val • f j n) _ _ _ (by simp) (by simpa [e]) ?_ ?_)
    fun r ⟨r1, r2⟩ => ?_
  · intro n it it' z _ hn e' _ _
    simp only [LeafHash.row_loop.body, e', bind_tc_ok]
    step as ⟨u, hu⟩
    step with sums_bit (hu ▸ h.get _) t ht as ⟨y, hy⟩
    step as ⟨y', hy'⟩; step as ⟨z', hz⟩
    exact ⟨_, hy' ▸ hy, by rw [hz]⟩
  · intro it it' z e; simp [LeafHash.row_loop.body, e]
  · simp only [← map_smul, ← map_sum]
    refine parse_spec x hc hd r fun n hn => ?_
    rw [Finset.sum_apply]
    by_cases c : n < N
    · exact r1 n (Nat.zero_le _) (e ▸ c)
    · rw [r2 n (.inr (by omega)), Array.repeat_val, get_replicate (n := (11#usize).val) _ hn, VrfRefine.AsconVrf.blk_zero]
      exact (sum_eq_zero fun j _ => by rw [Pi.smul_apply, hf j n (by omega), smul_zero]).symm
theorem total_spec : x.total l ⦃ r => ShareIs s r i (∑ j ∈ range (64 * B), cut (PP s) i (f j)) ⦄ := by
  unfold LeafHash.total LeafHash.total_loop
  have e : l.len.val = N := by simpa using h.1
  refine spec_bind (fill_loop _ (fun n (v : U128) => blk v = ∑ j ∈ range (64 * B), f j n) _ _ _ (by simp) (by simpa [e]) ?_ ?_)
    fun r ⟨r1, r2⟩ => ?_
  · intro n it it' z _ hn e' _ _
    simp only [LeafHash.total_loop.body, e', bind_tc_ok]
    step as ⟨u, hu⟩
    step with sums_total (hu ▸ h.get _) as ⟨y, hy⟩
    step as ⟨y', hy'⟩; step as ⟨z', hz⟩
    exact ⟨_, hy' ▸ hy, by rw [hz]⟩
  · intro it it' z e; simp [LeafHash.total_loop.body, e]
  · simp only [← map_sum]
    refine parse_spec x hc hd r fun n hn => ?_
    rw [Finset.sum_apply]
    by_cases c : n < N
    · exact r1 n (Nat.zero_le _) (e ▸ c)
    · rw [r2 n (.inr (by omega)), Array.repeat_val, get_replicate (n := (11#usize).val) _ hn, VrfRefine.AsconVrf.blk_zero]
      exact (sum_eq_zero fun j _ => hf j n (by omega)).symm
end

/-! ## Commitments -/
theorem str_com {c : ℕ} (h : 16 ≤ c) (h' : c ≤ 32) {w : ℕ → Blk} {a b : U128} (ha : blk a = w 1) (hb : blk b = w 2) :
    str (com (8 * c) w) = pack 16 (bit a.val) ++ pack (c - 16) (bit b.val) := by
  rw [str_eq_pack (com (8 * c) w) (fun k => flow w (128 + k)) fun _ => rfl]
  conv_lhs => rw [show c = 16 + (c - 16) by omega, pack_split]
  congr 1 <;> refine pack_congr fun k hk => ?_
  · simp only [flow, show (128 + k) / 128 = 1 by omega, ← ha, blk, show (128 + k) % 128 = k by omega]
  · simp only [flow, show (128 + (8 * 16 + k)) / 128 = 2 by omega, ← hb, blk, show (128 + (8 * 16 + k)) % 128 = k by omega]
theorem byte_eq (x : U8) {f} (h : ∀ j < 8, bit x.val j = f j) : byte x = Coded.number 8 f := Fin.ext (Nat.eq_of_testBit_eq fun j => by
  show x.val.testBit j = (Nat.ofBits _).testBit j
  rw [Nat.testBit_ofBits]
  split
  · rw [← h j ‹_›, bit]; cases x.val.testBit j <;> rfl
  · exact Nat.testBit_lt_two_pow ((byte x).isLt.trans_le (Nat.pow_le_pow_right (n := 2) (i := 8) (by omega) (by omega))))
/-- Column n holds block n of 64 leaves. -/
def ColsIs (l : List (Array U128 64#usize)) (N : ℕ) (g : ℕ → ℕ → Blk) : Prop := Are l N fun n a => ∀ k < 64, blk a.val[k]! = g k n
theorem length_batch {c : ℕ} (h : 16 ≤ c) (g : ℕ → Bits (Fin (8 * c))) : (batch c fun k => str (g k)).length = 64 * c := by
  rw [batch, List.length_append, length_flat (w := 16) _ (by simp; omega), length_flat (w := 64) _ (by simp)]; omega
theorem take_setSlice {α : Type} (l a : List α) (n m : ℕ) (h : m = n + a.length) (h' : m ≤ l.length) :
    (l.setSlice! n a).take m = l.take n ++ a := by
  have : min a.length (l.length - n) = a.length := by omega
  simp only [List.setSlice!, this, List.take_length]
  exact List.take_left' (by simp; omega)
theorem store_commitments_spec (x : LeafHash) (hc : x.commitment_bytes.val = s.c) (l : Slice (Array U128 64#usize)) {N g}
    (h : ColsIs l.val N g) (hN : 3 ≤ N) (v : alloc.vec.Vec U8) (hv : v.val.length < 2 ^ 31) :
    x.store_commitments l v ⦃ r => bytes r.val = bytes v.val ++ batch s.c fun k => str (com (8 * s.c) (g k)) ⦄ := by
  obtain ⟨-, -, -, -, b0, b1, -⟩ := Size.bounds s (Slice U8)
  have := usize_big
  have := VrfRefine.AsconVrf.Layout.block
  have := h.1
  have key := fun k hk => str_com (c := s.c) (by omega) (by omega) (h.2 1 (by omega) k hk) (h.2 2 (by omega) k hk)
  unfold LeafHash.store_commitments LeafHash.store_commitments_loop0 LeafHash.store_commitments_loop1
  refine spec_bind (index_loop _ (fun m (z : Array U8 1024#usize) => bytes (z.val.take (16 * m)) =
    (List.range m).flatMap fun k => (str (com (8 * s.c) (g k))).take 16) (fun z => bytes z.val =
    (List.range BATCH.val).flatMap fun k => (str (com (8 * s.c) (g k))).take 16) _ _ _ (by simp) (by simp) ?_ ?_) fun z hz => ?_
  · intro k it it' z hk e hz
    simp only [LeafHash.store_commitments_loop0.body, e, bind_tc_ok]
    rw [BATCH_val] at hk
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩; step as ⟨u, bk, u1, u2, u3⟩
    step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨b', hb'⟩; step as ⟨y, hy⟩; step as ⟨y', hy'⟩
    refine ⟨_, rfl, ?_⟩
    rw [u3, hy', hy, h1, take_setSlice _ _ _ _ (by simp; omega) (by simp; omega), bytes_append, hz, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, key _ hk, List.take_left' (by simp), to_slice_val, hb', str_blk, hb, ha, getElem!_pos l.val, getElem!_pos]
  · intro it it' z e hz
    simp only [LeafHash.store_commitments_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [← hz, List.take_of_length_le (by simp [BATCH_val])]⟩
  step as ⟨z', hz'⟩; step as ⟨w, hw⟩
  replace hw := congrArg bytes hw
  rw [bytes_append, hz', to_slice_val, hz] at hw
  have l1 : w.val.length = v.val.length + 16 * 64 := by
    have := congrArg List.length hw
    rwa [List.length_append, length_flat (w := 16) _ (by simp; omega), bytes_length, bytes_length, BATCH_val] at this
  step as ⟨n, hn⟩
  refine spec_mono (flat_loop _ (fun e => (List.range 64).map fun k => (str (com (8 * s.c) (g k))).getD (16 + e) 0) 64 (by simp) _ w ?_ ?_)
    fun r hr => by rw [hr, hw, batch, BATCH_val, hn, hc, VrfRefine.AsconVrf.Layout.block, List.append_assoc]
  · intro q it it' z hq e hz
    simp only [LeafHash.store_commitments_loop1.body, e, bind_tc_ok, LeafHash.store_commitments_loop1_loop0]
    refine spec_bind (fill_loop _ (fun k (y : U8) => byte y = (str (com (8 * s.c) (g k))).getD (16 + q.val) 0) _ _ _ (by simp)
      (by simp [BATCH_val]) ?_ ?_) fun a ⟨ha, _⟩ => ?_
    · intro k it it' z _ hk e _ _
      simp only [LeafHash.store_commitments_loop1_loop0.body, e, bind_tc_ok, Std.lift]
      rw [BATCH_val] at hk
      step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨b', hb'⟩; step as ⟨u, hu⟩; step as ⟨y, hy⟩; step as ⟨z', hz⟩
      refine ⟨_, ?_, by rw [hz]⟩
      rw [key _ hk, List.getD_append_right _ _ _ _ (by simp), length_pack, Nat.add_sub_cancel_left, pack_getD _ (by omega)]
      refine byte_eq _ fun j hj => ?_
      rw [UScalar.cast_val_eq, show UScalarTy.U8.numBits = 8 from rfl, bit_mod_of_lt hj, hy, hu, bit, Nat.testBit_shiftRight, hb', hb, ha,
        getElem!_pos l.val, getElem!_pos]; rfl
    · intro it it' z e; simp [LeafHash.store_commitments_loop1_loop0.body, e]
    · step as ⟨b, hb⟩; step as ⟨y, hy⟩
      refine ⟨y, ?_, rfl⟩
      rw [hy, bytes_append, hb, to_slice_val]
      congr 1
      refine List.ext_getElem (by simp) fun k h1 h2 => ?_
      have hk : k < 64 := by simpa using h2
      simp only [bytes, List.getElem_map, List.getElem_range, ← ha k (Nat.zero_le _) (BATCH_val ▸ hk)]
      rw [getElem!_pos]
  · intro it it' z e; simp [LeafHash.store_commitments_loop1.body, e]

/-! ## The ciphers -/
variable [Ext] [C : Computes s H] {d : Dg}
variable (H) in
def HashIs (x : LeafHash) (d : Dg) (i : Fin s.τ) : Prop := x.commitment_bytes.val = s.c ∧ x.depth.val = s.G.n i + 1 ∧
  Are x.ciphers.val (Cipher.blocks (PP s) i + 1) fun n c => C.Keyed128 c (ctr H d (Cipher.leafAt i n))
variable (H) in
/-- The leaf x with the number j, and its output. -/
def out (d : Dg) (i : Fin s.τ) (j : ℕ) (x : Blk) : ℕ → Blk :=
  spread (fun n => aes128 H (ctr H d (Cipher.leafAt i n))) (Cipher.blocks (PP s) i) x (x + num j)
theorem hash_new (hp : size p = s) (σ : salt.Salt) (hσ : SaltIs H σ d) (t : params.TreeShape) (ht : ShapeIs s t i) :
    LeafHash.new p σ t ⦃ x => HashIs H x d i ⦄ := by
  obtain ⟨-, -, -, -, -, b0, -, b⟩ := Size.bounds s (Slice U8)
  obtain ⟨-, b1, -⟩ := b i
  have := usize_big
  have hd := ht.2.1
  unfold LeafHash.new LeafHash.new_loop
  step with commitment_bytes_spec hp as ⟨c, hc⟩
  step with tail_spec as ⟨a, ha⟩
  step as ⟨a1, h1⟩; step as ⟨a2, h2⟩
  step with masks_spec as ⟨m, hm⟩
  have : m.val * t.depth.val ≤ 12 * 16 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨a3, h3⟩; step as ⟨a4, h4⟩; step as ⟨a5, h5⟩; step as ⟨n, hn⟩
  have e : n.val = Cipher.blocks (PP s) i + 1 := by rw [blocks_eq, hn, h5, h4, h3, h2, h1, ha, hc, hm, hd]; omega
  refine spec_bind (push_loop _ (fun n c => C.Keyed128 c (ctr H d (Cipher.leafAt i n))) _ _ ?_ ?_) fun v ⟨m, v1, v2⟩ =>
    (spec_ok _).2 ⟨hc, hd, by rw [← e, show v.val = m from v1]; exact v2⟩
  · intro k it it' z hk e hz
    simp only [LeafHash.new_loop.body, e, bind_tc_ok]
    refine spec_bind (leaf_cipher_spec σ hσ t ht k (by omega)) fun c hc => ?_
    simp at hz
    step as ⟨y, hy⟩
    exact ⟨c, y, hc, hy, rfl⟩
  · intro it it' z e; simp [LeafHash.new_loop.body, e]
theorem store_commitment_spec {x : LeafHash} (h : HashIs H x d i) (a : U128) (j : Usize) (v : alloc.vec.Vec U8) (hv : v.val.length < 2 ^ 31) :
    x.store_commitment a j v ⦃ r => bytes r.val = bytes v.val ++ str (com (8 * s.c) (out H d i j.val (blk a))) ⦄ := by
  obtain ⟨-, -, -, -, b0, b1, -⟩ := Size.bounds s (Slice U8)
  have := usize_big
  have := VrfRefine.AsconVrf.Layout.block
  have := blocks_eq i
  obtain ⟨h1, -, h2⟩ := h
  have := h2.1
  unfold LeafHash.store_commitment
  step as ⟨u, hu⟩; step as ⟨u', hu'⟩; step as ⟨y, hy⟩
  step as ⟨c0, e0⟩
  refine spec_bind (C.one128 _ _ _ (e0 ▸ h2.get _)) fun a0 f0 => ?_
  step as ⟨c1, e1⟩
  refine spec_bind (C.one128 _ _ _ (e1 ▸ h2.get _)) fun a1 f1 => ?_
  step as ⟨z1, g1⟩; step as ⟨c2, e2⟩
  refine spec_bind (C.one128 _ _ _ (e2 ▸ h2.get _)) fun a2 f2 => ?_
  step as ⟨z2, g2⟩; step as ⟨z1', g1'⟩; step as ⟨w, hw⟩
  have : w.val.length = v.val.length + 16 := by simpa [VrfRefine.AsconVrf.Layout.block] using congrArg List.length hw
  step as ⟨z2', g2'⟩; step as ⟨n, hn⟩; step as ⟨r, hr⟩
  have : blk y = blk a + num j.val := by rw [hy, blk_xor, hu', hu, blk_cast]
  rw [hr, hw, str_com (a := z1) (b := z2) (by omega) (by omega), g1', g2', hn, h1, VrfRefine.AsconVrf.Layout.block, List.append_assoc]
  · rw [g1, blk_xor, f1, f0, this, out, spread, if_neg (by omega), if_pos (by omega)]
  · rw [g2, blk_xor, f2, f0, this, out, spread, if_neg (by omega), if_pos (by omega)]
end Seeds
end VrfRefine.AsconVrf
