import VrfRefine.AsconVrf.Proof.Params
import VrfRefine.Primitives.Proof.Ascon
/-! # States, keys and the keyed function -/
noncomputable section
namespace VrfRefine.AsconVrf.Fn
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Primitives (el Lawful lanes bitsOf Words words_lawful)
open Vrf.Ascon (Lane State)
open ascon ascon.state ascon.function ascon.commitment ascon.constraints
open Vrf.Ascon (fwd lin put layer sbox unbox const chiFwd_bits)
open Keys (place lift)
open VrfRefine.Primitives (lanes_make)

theorem STATE_BITS_val : STATE_BITS.val = 320 := by unfold STATE_BITS; rfl
theorem SEED_BYTES_val : KeyCommitment.SEED_BYTES.val = 16 := by unfold KeyCommitment.SEED_BYTES; rfl
@[step] theorem STATE_BYTES_spec : STATE_BYTES ⦃ r => r.val = 40 ⦄ := by unfold STATE_BYTES; have := STATE_BITS_val; step*
@[step] theorem HALF_BYTES_spec : HALF_BYTES ⦃ r => r.val = 20 ⦄ := by unfold HALF_BYTES; step*
@[step] theorem HALF_ROWS_spec : HALF_ROWS ⦃ r => r.val = 160 ⦄ := by unfold HALF_ROWS; step*
@[step] theorem SECOND_spec : KeyCommitment.SECOND ⦃ r => r.val = 36 ⦄ := by
  unfold KeyCommitment.SECOND; have := SEED_BYTES_val; step*
@[step] theorem COUNT_spec : RoundConstraints.COUNT ⦃ r => r.val = 1280 ⦄ := by
  unfold RoundConstraints.COUNT; have := STATE_BITS_val; step*
@[step] theorem NIBBLES_spec : NIBBLES ⦃ r => r.val = 50 ⦄ := by
  have : LIFTED_KEY_BYTES.val = 25 := by unfold LIFTED_KEY_BYTES; rfl
  unfold NIBBLES; step*

/-- The bits of a state of words. -/
abbrev sv (s : vrf_primitives.ascon.State U64) : Block := lanes bitsOf s
theorem sv_apply (s : vrf_primitives.ascon.State U64) (i : Fin 5) (j : ZMod 64) : sv s i j = bit s.val[i.val]!.val j.val := by
  rw [getElem!_pos s.val i.val (by simp)]; rfl
theorem sum_blocks {M : Type} [AddCommMonoid M] (f : ℕ → M) (a b : ℕ) :
    ∑ n ∈ Finset.range a, ∑ t ∈ Finset.range b, f (b * n + t) = ∑ c ∈ Finset.range (b * a), f c := by
  induction a with
  | zero => simp
  | succ a ih => rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]
theorem bit_shift (w n j : ℕ) : bit (w >>> n) j = bit w (n + j) := by simp [bit, Nat.testBit_shiftRight]
theorem bit_xor' (a b j : ℕ) : bit (a ^^^ b) j = bit a j + bit b j := by
  simp only [bit, Nat.testBit_xor]; cases a.testBit j <;> cases b.testBit j <;> decide
theorem bit_and' (a b j : ℕ) : bit (a &&& b) j = bit a j * bit b j := by
  simp only [bit, Nat.testBit_and]; cases a.testBit j <;> cases b.testBit j <;> decide
theorem bit_high {ty : UScalarTy} (a : UScalar ty) {j : ℕ} (h : ty.numBits ≤ j) : bit a.val j = 0 := by
  rw [bit, Nat.testBit_lt_two_pow (a.hBounds.trans_le (Nat.pow_le_pow_right (by omega) h))]; rfl
theorem bit_cast {ty : UScalarTy} (t : UScalarTy) (a : UScalar ty) (j : ℕ) :
    bit (UScalar.cast t a).val j = if j < t.numBits then bit a.val j else 0 := by rw [UScalar.cast_val_eq, bit_mod]

@[step] theorem load_state_spec (b : Slice U8) (a : Usize) (h : a.val + 40 ≤ b.val.length) :
    load_state b a ⦃ s => sv s = blockAt fun k => bitAt (bytes b.val) (8 * a.val + k) ⦄ := by
  unfold load_state load_state_loop
  have := b.property
  step with fill_loop (N := 5#usize) _ (fun i (v : U64) => ∀ j < 64, bit v.val j = bitAt (bytes b.val) (8 * a.val + (64 * i + j))) 0#usize 5#usize _
    (by simp) le_rfl as ⟨w, h1, h2⟩
  · intro i it it' x _ hi e _ _
    simp only [load_state_loop.body, e, bind_tc_ok]
    step*
    refine ⟨_, fun j hj => ?_, by rw [a_post]⟩
    rw [i4_post, bit_cast, if_pos (by exact hj), i3_post, if_pos (by simpa)]; congr 1; omega
  · intro it it' x e
    simp [load_state_loop.body, e]
  · funext i j; rw [sv_apply]; exact h1 _ (by simp) i.isLt _ j.val_lt
theorem flat_sv (s) {k : ℕ} (h : k < 320) : AsconVrf.flat (sv s) k = bit s.val[k / 64]!.val (k % 64) := by
  rw [AsconVrf.flat, sv_apply, ZMod.val_natCast, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
@[step] theorem state_bytes_spec (s) : state_bytes s ⦃ r => bytes r.val = block (sv s) ⦄ := by
  unfold state_bytes state_bytes_loop
  step as ⟨n, hn⟩
  refine spec_mono (index_loop _ (fun k q => q.1 = s ∧ ∀ i < k, ∀ j < 8, bit q.2.val[i]!.val j = bit s.val[i / 8]!.val (8 * (i % 8) + j))
    (fun r => ∀ i < 40, ∀ j < 8, bit r.val[i]!.val j = bit s.val[i / 8]!.val (8 * (i % 8) + j)) _ n _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) ?_
  · rintro i it it' ⟨_, x⟩ hi e ⟨rfl, h⟩
    simp only [state_bytes_loop.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, rfl, fun k hk j hj => ?_⟩
    by_cases c : k = i.val
    · subst c
      simp only [a_post]
      rw [show (x.set i i6).val[i.val]! = i6 by simp_lists, i6_post, bit_cast, if_pos (by exact hj), i5_post, bit_shift, i4_post, i3_post,
        i2_post, getElem!_pos _ _ (by scalar_tac)]
      simp only [i1_post]
    · simp only [a_post]
      rw [show (x.set i i6).val[k]! = x.val[k]! by simp_lists]; exact h k (by omega) j hj
  · rintro it it' ⟨_, x⟩ e ⟨rfl, h⟩
    simp only [state_bytes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hn] at h; exact h⟩
  · intro r h
    refine ext_bitAt (by simp) fun k hk => ?_
    have hk : k < 320 := by simpa using hk
    rw [bitAt_bytes, h _ (by omega) _ (by omega), block, bitAt_pack, if_pos (by omega), flat_sv _ hk]
    rw [show k / 8 / 8 = k / 64 by omega, show 8 * (k / 8 % 8) + k % 8 = k % 64 by omega]

theorem bitsOf_zero : bitsOf 0#u64 = 0 := funext fun j => by simp [bitsOf, Vrf.Ascon.lane]
theorem bitsOf_k3 (k : Key) : bitsOf (UScalar.cast .U64 k.k3) = place (secret k) 2 := funext fun j => by
  have := j.val_lt
  show bit (UScalar.cast .U64 k.k3).val j.val = if h : j.val < 8 then bit k.k3.val j.val else 0
  rw [bit_cast, if_pos (by exact this)]; split
  · rfl
  · exact bit_high _ (by simp; omega)
@[step] theorem input_mask_spec (k : Key) : k.input_mask ⦃ s => sv s = place (secret k) ⦄ := by
  unfold Key.input_mask
  step*
  rw [sv, lanes_make, bitsOf_zero, i_post, bitsOf_k3]; rfl
@[step] theorem output_mask_spec (k : Key) : k.output_mask ⦃ s => sv s = put 3 ((secret k).1, (secret k).2.1) ⦄ := by
  simp only [Key.output_mask, spec_ok]
  rw [sv, lanes_make, bitsOf_zero]; funext i; fin_cases i <;> rfl
@[step] theorem middle_state_spec (k : Key) (h) : k.middle_state h ⦃ s => sv s = fwd 0 6 (sv h + place (secret k)) ⦄ := by
  unfold Key.middle_state
  have := words_lawful
  step*
  rw [sv, s_post, chiFwd_bits]; simp_all
@[step] theorem key_evaluate_spec (k : Key) (h) : k.evaluate h ⦃ s => sv s = AsconVrf.fn (secret k) (sv h) ⦄ := by
  unfold Key.evaluate
  have := words_lawful
  step*
  simp only [sv, chiFwd_bits, AsconVrf.fn, Vrf.Ascon.perm_eq] at *
  simp only [*]; rfl
/-- The four words hold the lifted key. -/
def LiftIs (a : Array U64 4#usize) (k : Keys.Key) : Prop :=
  ∀ c < 256, bit a.val[c / 64]!.val (c % 64) = if h : c < 200 then lift k ⟨c, h⟩ else 0
@[step] theorem lifted_spec (k : Key) : k.lifted ⦃ a => LiftIs a (secret k) ⦄ := by
  unfold Key.lifted
  step*
  intro c hc
  have : c / 64 = 0 ∨ c / 64 = 1 ∨ c / 64 = 2 ∨ c / 64 = 3 := by omega
  simp only [Keys.lift, secret, ZMod.val_natCast]
  rcases this with e | e | e | e <;> rw [e]
  · rw [dif_pos (by omega), if_pos (by omega)]; rfl
  · rw [dif_pos (by omega), if_neg (by omega), if_pos (by omega)]; rfl
  · rw [dif_pos (by omega), if_neg (by omega), if_neg (by omega), dif_pos (by omega), ← bit_and', ← UScalar.val_and, ← i_post]; rfl
  · show bit i1.val _ = _
    rw [i1_post, bit_cast, if_pos (by simp; omega)]
    split
    · rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), show c % 64 = c - 192 by omega]
    · exact bit_high _ (by simp; omega)
end VrfRefine.AsconVrf.Fn
