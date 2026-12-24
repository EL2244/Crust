import VrfRefine.AsconVrf.Proof.Tables
import VrfRefine.AsconVrf.Proof.Fields
/-! # Writing and parsing proofs and keys -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Primitives (el)
open Gadget Shape
open lean lean.params lean.proof
variable {s : Size} {p : Params}

theorem pack_split (m n : ℕ) (f : ℕ → F2) : pack (m + n) f = pack m f ++ pack n fun k => f (8 * m + k) :=
  ext_bitAt (by simp) fun k l => by
    rw [length_pack] at l
    rw [bitAt_append, length_pack, bitAt_pack, bitAt_pack, bitAt_pack, if_pos l]
    split
    · rfl
    · rw [if_pos (by omega)]; congr 1; omega
theorem pack_congr {n : ℕ} {f g : ℕ → F2} (h : ∀ k < 8 * n, f k = g k) : pack n f = pack n g :=
  ext_bitAt (by simp) fun k l => by rw [length_pack] at l; rw [bitAt_pack, bitAt_pack, if_pos l, if_pos l, h k l]
@[step] theorem store_elements_spec (v : alloc.vec.Vec U8) (a : Slice U128) {n} {f : Fin n → Gf 128} (h : Els a.val f)
    (l : v.val.length + 16 * n ≤ Usize.max) : store_elements v a ⦃ r => bytes r.val = bytes v.val ++ elements f ⦄ := by
  obtain ⟨rfl, h⟩ := h
  have := Layout.block
  unfold store_elements store_elements_loop
  refine index_loop _ (fun k x => bytes x.val = bytes v.val ++ pack (16 * k) fun j => bit a.val[j / 128]!.val (j % 128)) _ _ _ _
    (by simp) (by simp [pack]) ?_ ?_
  · intro i it it' x hi e hx
    have := congrArg List.length hx
    simp only [nums, length_pack] at this hi
    simp only [store_elements_loop.body, e, bind_tc_ok]
    step as ⟨g, hg⟩
    step as ⟨g', hg'⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [hy, hx, mul_add, pack_split, List.append_assoc, Layout.block]
    congr 2
    refine pack_congr fun k l => ?_
    rw [show (8 * (16 * i.val) + k) / 128 = i.val by omega, show (8 * (16 * i.val) + k) % 128 = k by omega, hg', hg, getElem!_pos a.val _ hi]
  · intro it it' x e hx
    simp only [store_elements_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hx.trans (congrArg _ (eq_put (row_injective Fin.val_injective) (by simp) (fun z m => ?_) fun k m e => ?_))⟩
    · have := z.2.2
      rw [bitAt_pack, if_pos (by simpa using m), toK_symm, ← h, word_el]; congr 3 <;> omega
    · exact ((row_onto (w := 128) (m := a.val.length) (fun k l => ⟨⟨k, l⟩, rfl⟩) (by omega)).elim e).elim
theorem bit_or_shift {a b k j : ℕ} (h : a < 2 ^ k) : bit (a ||| b <<< k) j = if j < k then bit a j else bit b (j - k) := by
  by_cases l : j < k
  · simp [bit, l, l.not_ge]
  · simp [bit, l, not_lt.1 l, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 l)))]
@[step] theorem store_garbled_spec (v : alloc.vec.Vec U8) (a) {z} (h : MaskBitsIs s a z) (l : v.val.length + 468 ≤ Usize.max) :
    store_garbled v a ⦃ r => bytes r.val = bytes v.val ++ put 468 (garbledAt s _) z.uncurry ⦄ := by
  have := Layout.products
  unfold store_garbled store_garbled_loop
  step as ⟨n, hn⟩
  refine index_loop _ (fun k x => bytes x.val = bytes v.val ++ pack (3 * k) fun j => bit a.val[j / 12]!.val (j % 12)) _ _ _ _
    (by simp) (by simp [pack]) ?_ ?_
  · intro i it it' x hi e hx
    have := congrArg List.length hx
    simp only [nums, length_pack] at this
    simp only [store_garbled_loop.body, e, bind_tc_ok, Layout.masks]
    step*
    have a1 : low.val = a.val[i.val]!.val := by rw [low_post, i1_post, getElem!_pos a.val _ (by simp; omega)]; simp
    have a2 : high.val = a.val[i3.val]!.val := by rw [high_post, i4_post, getElem!_pos a.val _ (by simp; omega)]; simp
    have a3 : i6.val = high.val <<< 12 := by
      have := h.1 i3.val (by omega)
      rw [i6_post, Nat.shiftLeft_eq]; simp only [U128.size, U128.numBits, UScalarTy.numBits]; omega
    refine ⟨_, rfl, ?_⟩
    rw [bytes1_post, hx, mul_add, pack_split, List.append_assoc]
    congr 2
    refine pack_congr fun k l => ?_
    rw [i7_post, UScalar.val_or, a3, bit_or_shift (a1 ▸ h.1 _ (by omega)), a1, a2]
    split <;> congr 3 <;> omega
  · intro it it' x e hx
    simp only [store_garbled_loop.body, e, bind_tc_ok]
    rw [show 3 * n.val = 468 by omega] at hx
    refine (spec_ok _).2 ⟨_, rfl, hx.trans (congrArg _ (eq_put (garbledAt_injective s _) (by simp) (fun y m => ?_) fun k m e => ?_))⟩
    · have := mno_lt s _ y.2
      rw [bitAt_pack, if_pos m, garbledAt, Function.uncurry, ← h.2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt this,
        Nat.mul_add_mod, Nat.mod_eq_of_lt this]; rfl
    · exact ((garbledAt_onto s _ m).elim e).elim
theorem parses : Parses := fun p x => by
  unfold Proof.from_bytes
  step with encoded_len_spec (p := p) rfl as ⟨n, hn⟩
  split
  · next c => simp only [spec_ok]; exact ⟨hn, by simp, by simpa using Ne.symm (bne_iff_ne.1 c)⟩
  next c =>
  have l : x.val.length = (size p).len := by simp only [nums, not_not] at c; omega
  simp only [to_vec_eq, bind_tc_ok]
  step with challenge_spec ⟨p, ⟨x⟩⟩ ⟨rfl, l⟩ as ⟨o, ho⟩
  cases o with
  | none => exact (spec_ok _).2 ⟨l, ho⟩
  | some c => exact (spec_ok _).2 ⟨rfl, rfl, ⟨_, ho.2.2, ho.2.1⟩, vec_clone _⟩
@[step] theorem exact_length_spec (N : Usize) (x : Slice U8) : vrf.exact_length N x ⦃ r => match r with
    | .Ok a => a.val = x.val | .Err e => x.val.length ≠ N.val ∧ e = .Length N x.len ⦄ := by
  unfold vrf.exact_length
  dsimp only
  split
  · next c => simpa [nums] using c
  · next c =>
    simp only [nums, not_not] at c
    step*
    subst_vars
    exact Array.from_slice_val _ _ c
theorem keys : Keys := ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun x => by
  unfold vrf.PublicKey.Insts.CoreConvertTryFromShared0SliceU8Error.try_from
  step as ⟨r, hr⟩
  cases r <;> simpa [core.result.Result.Insts.CoreOpsTry.branch, vrf.PublicKey.from_bytes,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using hr⟩
end VrfRefine.AsconVrf
