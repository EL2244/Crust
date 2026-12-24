import VrfRefine.AsconVrf.Proof.AsconMatrix
/-! # Key generation -/
noncomputable section
namespace VrfRefine.AsconVrf.Fn
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Primitives (el Lawful lanes bitsOf Words words_lawful)
open Vrf.Ascon (Lane State)
open ascon ascon.commitment ascon.function
variable {s : Size} {H : Tables s}

theorem parity (w n : ℕ) : ((((List.range n).filter w.testBit).length : ℕ) : ZMod 2) = ∑ j ∈ Finset.range n, bit w j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, Nat.cast_add, ih, Finset.sum_range_succ, bit]
    cases h : w.testBit n <;> simp [h]
theorem bit_parity (n : ℕ) : bit (n % 2) 0 = n := by
  rw [← ZMod.natCast_mod n 2]; rcases Nat.mod_two_eq_zero_or_one n with e | e <;> rw [e] <;> rfl
@[step] theorem row_product_spec (row a) {k} (h : LiftIs a k) : row_product row a ⦃ r => r.val < 2 ∧
    bit r.val 0 = ∑ c : Fin 200, bit row.val[c.val / 64]!.val (c.val % 64) * Keys.lift k c ⦄ := by
  unfold row_product
  step*
  have e : (UScalar.cast .U8 i15).val = i14.val % 2 := by rw [UScalar.cast_val_eq, i15_post]; simp; omega
  refine ⟨by omega, ?_⟩
  let f (c : ℕ) := bit row.val[c / 64]!.val (c % 64) * bit a.val[c / 64]!.val (c % 64)
  have : ∑ c ∈ Finset.range (200 + 56), f c = ∑ c : Fin 200, bit row.val[c.val / 64]!.val (c.val % 64) * Keys.lift k c := by
    rw [Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range 56), add_zero, Finset.sum_range]
    · exact Finset.sum_congr rfl fun c _ => by simp only [f]; rw [h _ (by omega), dif_pos c.isLt]
    · intro c hc
      simp only [f]; rw [h _ (by simp at hc; omega), dif_neg (by omega), mul_zero]
  have sb : ∑ c ∈ Finset.range (200 + 56), f c = ∑ j ∈ Finset.range 64, ∑ n ∈ Finset.range 4, f (64 * n + j) := by
    rw [Finset.sum_comm, sum_blocks]
  rw [e, bit_parity, i14_post, parity, ← this, sb]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j < 64 := by simpa using hj
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, f, Nat.mul_add_div (show 0 < 64 by omega), Nat.mul_add_mod,
    Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, add_zero]
  simp only [bang, UScalar.val_xor, UScalar.val_and, bit_xor', bit_and', *]
@[step] theorem add_product_spec [Ext] [Computes s H] (b : Array U8 56#usize) (a : Usize) (d w) {k} (h : LiftIs w k) (l : a.val + 20 ≤ 56) :
    add_product b a d w ⦃ r => ∀ n < 448, bitAt (bytes r.val) n = bitAt (bytes b.val) n +
      if 8 * a.val ≤ n ∧ n < 8 * a.val + 160 then (mat H (bits 256 d)).mulVec (Keys.lift k) (Fin.ofNat _ (n - 8 * a.val)) else 0 ⦄ := by
  unfold add_product add_product_loop
  step
  step as ⟨v, v1, _, v3⟩
  · simp
  simp only [with_capacity_val, List.length_nil, zero_add] at v1 v3
  step as ⟨m, hm⟩
  refine index_loop _ (fun i r => ∀ n < 448, bitAt (bytes r.val) n = bitAt (bytes b.val) n +
      if 8 * a.val ≤ n ∧ n < 8 * a.val + i then (mat H (bits 256 d)).mulVec (Keys.lift k) (Fin.ofNat _ (n - 8 * a.val)) else 0)
    _ _ _ _ (by simp) (fun n _ => by simp) ?_ ?_
  · rintro i it it' x hi e hx
    simp only [add_product_loop.body, e, bind_tc_ok]
    step as ⟨row, hrow⟩
    step as ⟨p, p1, p2⟩
    step
    step as ⟨i3, h3, _⟩
    step*
    refine ⟨_, rfl, fun n hn => ?_⟩
    have hp : ∀ j < 8, bit i3.val j = if j = i.val % 8 then bit p.val 0 else 0 := by
      have : ∀ p < 2, ∀ u < 8, ∀ j < 8, bit (p <<< u % 256) j = if j = u then bit p 0 else 0 := by decide +kernel
      rw [h3, i2_post, show U8.size = 256 by simp [U8.size, U8.numBits]]; exact this _ p1 _ (by omega)
    have := hx n hn
    rw [bitAt_bytes] at this ⊢
    rw [a1_post, get_set _ _ (by simp; omega)]
    by_cases c : n / 8 = i5.val
    · rw [if_pos c, i7_post, UScalar.val_xor, bit_xor', i6_post, bang, ← c, this, hp _ (by omega), add_assoc]
      by_cases c' : n % 8 = i.val % 8
      · rw [if_neg (by omega), if_pos c', if_pos (by omega), zero_add, p2, hrow, bang]
        have := v3 ⟨i.val, by omega⟩
        simp only [zero_add] at this
        simp only [this, Matrix.mulVec, dotProduct]
        rw [show Fin.ofNat 160 (n - 8 * a.val) = ⟨i.val, by omega⟩ from Fin.ext (by simp; omega)]
      · rw [if_neg c', add_zero]; congr 2; simp; omega
    · rw [if_neg c, this]; congr 2; simp; omega
  · rintro it it' x e hx
    simp only [add_product_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hm] at hx⟩
theorem bitAt_str {n : ℕ} (v : Bits (Fin n)) {k : ℕ} (h : k < n) : bitAt (str v) k = v ⟨k, h⟩ := by
  simpa [Coded.get] using congrFun (get_str v) ⟨k, h⟩
theorem half_flat (z : Block) (i : Fin 160) : Keys.half 0 z i = AsconVrf.flat z i ∧ Keys.half 1 z i = AsconVrf.flat z (160 + i) := by
  constructor <;> simp only [Keys.half, AsconVrf.flat]
  · exact congrArg₂ z (Fin.ext (by simp; omega)) (by simp)
  · exact congrArg₂ z (Fin.ext (by simp; omega)) (by simp)
@[step] theorem commitment_new_spec [Ext] [Computes s H] (r : Array U8 16#usize) (k : Key) :
    KeyCommitment.new r k ⦃ p => keyAt (bytes p.val) = commitOf H (bits 128 r) (secret k) ⦄ := by
  unfold KeyCommitment.new
  have := words_lawful
  have := SEED_BYTES_val
  step
  step with o_point as ⟨a, ha⟩
  iterate 12 step
  step with o_first as ⟨d, hd⟩
  iterate 4 step
  step with o_second as ⟨d', hd'⟩
  step*
  have hb : (index_mut_back1 s9).val = r.val ++ z.val := by
    rw [s7_post2, s4_post2, s9_post, s8_post, s6_post, s5_post, this]; refine (set_two ?_ ?_).trans ?_ <;> simp
  have tr : text r.to_slice = str (bits 128 r) := by rw [str_bits (n := 128) r rfl]; simp [text]
  have hz : sv s3 = Vrf.Ascon.fwd 0 11 (state (shake H .point (str (bits 128 r))) + Keys.place (secret k)) := by
    rw [sv, s3_post, Vrf.Ascon.chiFwd_bits, ← sv, s2_post, point_post, s1_post, ← tr, ← s_post, ← ha]
    simp only [Array.val_to_slice, Nat.mul_zero, zero_add, state_bits]
    exact (Vrf.Ascon.fwd_add 0 6 5 _).symm
  have b2 (n) : bitAt (bytes (index_mut_back1 s9).val) n = if n < 128 then bitAt (bytes r.val) n else
      if n < 448 then AsconVrf.flat (sv s3) (n - 128) else 0 := by
    rw [hb, bytes_append, bitAt_append, z_post, block, bitAt_pack]
    rw [show (bytes r.val).length = 16 by simp]
    simp only [show n - 8 * 16 < 8 * 40 ↔ n < 448 by omega]
  simp only [b2, this, hd, s10_post, tr] at bytes3_post
  have e1 : (keyAt (bytes bytes3.val)).1 = bits 128 r := funext fun i => by
    simp only [keyAt, bits, Coded.get, Nat.mul_zero, zero_add]
    rw [bytes3_post _ (by omega), if_pos i.isLt, if_neg (by omega), add_zero]
  have e2 : (keyAt (bytes bytes3.val)).2.1 = (commitOf H (bits 128 r) (secret k)).2.1 := funext fun i => by
    simp only [keyAt, Coded.get, commitOf, build, Pi.add_apply, (half_flat _ i).1, ← hz]
    rw [bytes3_post _ (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel_left, Fin.ofNat_val_eq_self]
  have t2 : text s11 = str (bits 128 r) ++ str (commitOf H (bits 128 r) (secret k)).2.1 := by
    rw [← e2, ← e1, prefix_str, text, s11_post, i_post]; simp [List.slice]
  simp only [hd', t2, i1_post] at bytes4_post
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · refine .trans ?_ (congrFun e1 i)
    simp only [keyAt, Coded.get]
    rw [bytes4_post _ (by omega), if_neg (by omega), add_zero]
  · refine .trans ?_ (congrFun e2 i)
    simp only [keyAt, Coded.get]
    rw [bytes4_post _ (by omega), if_neg (by omega), add_zero]
  · simp only [keyAt, Coded.get]
    rw [bytes4_post _ (by omega), if_pos (by omega), bytes3_post _ (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), add_zero,
      Nat.add_sub_cancel_left, Fin.ofNat_val_eq_self, show 8 * 36 + i.val - 128 = 160 + i.val by omega, ← (half_flat _ i).2, hz]
    rfl
end VrfRefine.AsconVrf.Fn
