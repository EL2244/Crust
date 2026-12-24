import VrfRefine.AsconVrf.Proof.AsconState
import VrfRefine.AsconVrf.Proof.AsconWires
import VrfRefine.AsconVrf.Proof.AsconStmt
/-! # The points and matrices of a public key -/
noncomputable section
namespace VrfRefine.AsconVrf.Fn
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Primitives (el Lawful lanes bitsOf Words words_lawful)
open Vrf.Ascon (Lane State)
open ascon ascon.commitment ascon.statement
variable {s : Size} {H : Tables s}

/-- The rows of l from place a are those of M. -/
def MatIs (l : List (Array U64 4#usize)) (a : ℕ) (M : AsconVrf.Mat) : Prop :=
  ∀ (i : Fin 160) (c : Fin 200), bit l[a + i.val]!.val[c.val / 64]!.val (c.val % 64) = M i c
theorem draw_loop (v : alloc.vec.Vec (Array U64 4#usize)) (b : alloc.vec.Vec U128) (n : Usize) (hn : n.val = 160) (hb : b.val.length = 320)
    (hv : v.val.length ≤ 160) : draw_matrix_loop ⟨0#usize, n⟩ v b ⦃ r => r.val.length = v.val.length + 160 ∧
      (∀ i < v.val.length, r.val[i]! = v.val[i]!) ∧ ∀ i < 160, ∀ c < 256,
        bit r.val[v.val.length + i]!.val[c / 64]!.val (c % 64) = bit b.val[2 * i + c / 128]!.val (c % 128) ⦄ := by
  unfold draw_matrix_loop
  have := usize_big
  refine index_loop _ (fun k r => r.val.length = v.val.length + k ∧ (∀ i < v.val.length, r.val[i]! = v.val[i]!) ∧ ∀ i < k, ∀ c < 256,
    bit r.val[v.val.length + i]!.val[c / 64]!.val (c % 64) = bit b.val[2 * i + c / 128]!.val (c % 128)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2, h3⟩
    simp only [draw_matrix_loop.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, by simp [rows1_post, h1, add_assoc], fun j hj => ?_, fun j hj c hc => ?_⟩
    · rw [rows1_post, List.getElem!_append_left _ _ _ (by omega), h2 j hj]
    by_cases a : j = i.val
    · subst a
      rw [rows1_post, List.getElem!_append_right _ _ _ (by omega), h1, Nat.sub_self]
      have : c / 64 = 0 ∨ c / 64 = 1 ∨ c / 64 = 2 ∨ c / 64 = 3 := by omega
      have m : c % 64 < UScalarTy.U64.numBits := by simp; omega
      simp only [bang] at *
      rcases this with q | q | q | q <;> rw [q]
      · show bit i4.val _ = _
        rw [i4_post, bit_cast, if_pos m, low_post, b_post, i1_post, show c / 128 = 0 by omega, show c % 128 = c % 64 by omega]; rfl
      · show bit i6.val _ = _
        rw [i6_post, bit_cast, if_pos m, i5_post, bit_shift, low_post, b_post, i1_post, show c / 128 = 0 by omega,
          show c % 128 = 64 + c % 64 by omega]; rfl
      · show bit i7.val _ = _
        rw [i7_post, bit_cast, if_pos m, high_post, b1_post, i3_post, i2_post, show c / 128 = 1 by omega, show c % 128 = c % 64 by omega]
      · show bit i9.val _ = _
        rw [i9_post, bit_cast, if_pos m, i8_post, bit_shift, high_post, b1_post, i3_post, i2_post, show c / 128 = 1 by omega,
          show c % 128 = 64 + c % 64 by omega]
    · rw [rows1_post, List.getElem!_append_left _ _ _ (by omega), h3 j (by omega) c hc]
  · rintro it it' x e h
    simp only [draw_matrix_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hn] at h⟩
@[step] theorem draw_matrix_spec [Ext] [Computes s H] (k : Array U8 32#usize) (v) (hv : v.val.length ≤ 160) : draw_matrix k v ⦃ r =>
    r.val.length = v.val.length + 160 ∧ (∀ i < v.val.length, r.val[i]! = v.val[i]!) ∧ MatIs r.val v.val.length (mat H (bits 256 k)) ⦄ := by
  unfold draw_matrix
  step with o_key256 as ⟨c, hc⟩
  iterate 2 step
  step with o_stream c _ 0#u128 i1 (by omega) hc as ⟨b, hb⟩
  have l : b.val.length = 320 := by have := congrArg List.length hb; simp at this; omega
  step
  step with draw_loop as ⟨r, h1, h2, h3⟩
  refine ⟨h1, h2, fun i c => ?_⟩
  rw [h3 _ i.isLt _ (by omega)]
  have := congrArg (·[2 * i.val + c.val / 128]?) hb
  simp only [List.getElem?_map] at this
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_range (by omega), bang] at this
  simpa [blk, mat, Keys.rows, ctr] using congrFun (Option.some.inj this) ⟨c.val % 128, by omega⟩

theorem state_bits (a : Array U8 40#usize) : (blockAt fun k => bitAt (bytes a.val) k) = state (bits 320 a) := by
  funext i j
  have := j.val_lt
  simp only [state, blockAt, bits, Coded.get, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]; simp
theorem seed_str (k : Array U8 56#usize) : str (keyAt (bytes k.val)).1 = bytes (k.val.take 16) := by
  rw [bytes_take]; exact str_get (n := 16) (bytes k.val) 0 (by simp)
theorem prefix_str (k : Array U8 56#usize) :
    str (keyAt (bytes k.val)).1 ++ str (keyAt (bytes k.val)).2.1 = bytes (k.val.take 36) := by
  rw [seed_str, bytes_take, bytes_take, show 36 = 16 + 20 from rfl, List.take_add]
  exact congrArg _ (str_get (n := 20) (bytes k.val) 16 (by simp))
@[step] theorem seed_spec' (k : KeyCommitment) : k.seed ⦃ r => r.val = k.val.take 16 ⦄ := by
  unfold KeyCommitment.seed
  have := SEED_BYTES_val
  step*
  simp [*, List.slice]
@[step] theorem point_spec [Ext] [Computes s H] (k : KeyCommitment) : k.point ⦃ r => sv r = (readOf H (keyAt (bytes k.val))).1 ⦄ := by
  unfold KeyCommitment.point
  step
  step with o_point as ⟨a, ha⟩
  step*
  simp only [r_post, s1_post, Array.val_to_slice, readOf, seed_str, ← s_post]
  simpa [text] using (state_bits a).trans (congrArg state ha)
@[step] theorem input_point_spec [Ext] [Computes s H] (k : KeyCommitment) (x) : input_point k x ⦃ r => sv r = pointOf H (keyAt (bytes k.val)) x ⦄ := by
  unfold input_point
  step with o_input as ⟨a, ha⟩
  step*
  simp only [r_post, s_post, Array.val_to_slice, pointOf, key_keyAt (x := bytes k.val) (by simp)]
  simpa using (state_bits a).trans (congrArg state ha)
@[step] theorem masked_state_spec (k : KeyCommitment) : k.masked_state ⦃ r => sv r = blockAt fun n => bitAt (bytes k.val) (128 + n) ⦄ := by
  unfold KeyCommitment.masked_state
  have := SEED_BYTES_val
  step*
  simp [*]
@[step] theorem matrix_spec [Ext] [Computes s H] (k : KeyCommitment) : k.matrix ⦃ r => r.val.length = 320 ∧
    MatIs r.val 0 (readOf H (keyAt (bytes k.val))).2.1 ∧ MatIs r.val 160 (readOf H (keyAt (bytes k.val))).2.2 ⦄ := by
  unfold KeyCommitment.matrix
  iterate 3 step
  step with o_first as ⟨a, ha⟩
  step as ⟨v, v1, _, v3⟩
  · simp
  simp only [with_capacity_val, List.length_nil, zero_add] at v1 v3
  step
  step
  step with o_second as ⟨b, hb⟩
  step as ⟨w, w1, w2, w3⟩
  all_goals try omega
  simp only [readOf, prefix_str]
  simp only [seed_str]
  rw [v1] at w1 w2 w3
  refine ⟨w1, fun i c => ?_, ?_⟩
  · rw [w2 _ (by omega), v3, ha, text, s_post]
  · simpa [hb, text, s1_post, i2_post, List.slice] using w3
end VrfRefine.AsconVrf.Fn
