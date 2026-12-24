import VrfRefine.AsconVrf.Proof.AsconKeys
import Common.Tools.Mean
/-! # Secret keys and their law -/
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

/-- The 17 bytes encode the secret. -/
def Encodes (b : Bytes) (k : Key) : Prop :=
  ∀ n < 136, bitAt b n = if n < 64 then bit k.k1.val n else if n < 128 then bit k.k2.val (n - 64) else bit k.k3.val (n - 128)
@[step] theorem key_from_spec (b) : Key.from_bytes b ⦃ k => Encodes (bytes b.val) k ⦄ := by
  unfold Key.from_bytes
  step*
  intro n hn
  simp only [i1_post, i3_post, bit_cast, i_post, i2_post, s_post, s1_post, Array.val_to_slice, UScalarTy.numBits]
  split
  · simp
  split
  · rw [if_pos (by omega), if_pos (by omega)]; congr 1; omega
  · rw [bitAt_bytes, i4_post, bang, show n / 8 = 16 by omega, show n % 8 = n - 128 by omega]
@[step] theorem key_to_spec (k : Key) : k.to_bytes ⦃ b => Encodes (bytes b.val) k ⦄ := by
  unfold Key.to_bytes
  step*
  have : b.val = a.val ++ a1.val ++ [k.k3] := by
    have l1 : a.val.length = 8 := by simp
    have l2 : a1.val.length = 8 := by simp
    simp only [b_post, Array.set_val_eq, s3_post2, s_post2, s5_post, s4_post, s2_post, s1_post, Array.val_to_slice]
    simp [List.setSlice!, l1, l2, List.drop_append, List.take_of_length_le]
  intro n hn
  have e1 : bytes a.val = le 8 k.k1.val := by rw [a_post]; exact toLE_bytes 8 k.k1.bv
  have e2 : bytes a1.val = le 8 k.k2.val := by rw [a1_post]; exact toLE_bytes 8 k.k2.bv
  rw [this, bytes_append, bytes_append, e1, e2, List.append_assoc, bitAt_append, bitAt_append, Rust.le_length, Rust.le_length]
  split
  · rw [bitAt_le, if_pos ‹_›]
  split
  · rw [if_pos (by omega), bitAt_le, if_pos ‹_›]
  · rw [if_neg (by omega), bitAt_bytes, show (n - 8 * 8 - 8 * 8) / 8 = 0 by omega, show (n - 8 * 8 - 8 * 8) % 8 = n - 128 by omega]; rfl
theorem Encodes.secret {b : Bytes} {k} (h : Encodes (b.drop 16) k) : secret k = secretAt b 16 := by
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
  · have := j.val_lt
    have := h j.val (by omega)
    rw [if_pos (by omega), bitAt_drop] at this; exact this.symm
  · have := j.val_lt
    have := h (64 + j.val) (by omega)
    rw [if_neg (by omega), if_pos (by omega), bitAt_drop, Nat.add_sub_cancel_left, ← add_assoc] at this; exact this.symm
  · have := h (128 + j.val) (by omega)
    rw [if_neg (by omega), if_neg (by omega), bitAt_drop, Nat.add_sub_cancel_left, ← add_assoc] at this; exact this.symm
/-- The key that the bytes b give. -/
def Generated (H : Tables s) (b : Bytes) (k : vrf.SecretKey) : Prop :=
  keyAt (bytes k.public_key.val) = commitOf H (Coded.get b 0 Fin.val) (secret k.key) ∧ Encodes (b.drop 16) k.key
theorem secret_from_spec [Ext] [Computes s H] (b) : vrf.SecretKey.from_bytes b ⦃ k => Generated H (bytes b.val) k ⦄ := by
  unfold vrf.SecretKey.from_bytes
  have := SEED_BYTES_val
  step*
  have e1 : (to_slice_mut_back s2).val = b.val.take 16 := by simp [*, List.slice, Array.from_slice]
  have e2 : (to_slice_mut_back1 s5).val = b.val.drop 16 := by simp [*, Array.from_slice]
  rw [e2, bytes_drop] at key2_post
  refine ⟨kc_post.trans ?_, key2_post⟩
  congr 1; funext i
  simp only [bits, Coded.get, e1, bytes_take, bitAt_take]
  rw [if_pos (by omega)]
theorem commit_fst (r k) : (commitOf H r k).1 = r := by unfold commitOf build; rfl
theorem secret_to {b : Array U8 33#usize} {k} (h : Generated H (bytes b.val) k) : k.to_bytes = ok b := by
  suffices k.to_bytes ⦃ r => r = b ⦄ by obtain ⟨r, e, rfl⟩ := spec_imp_exists this; exact e
  unfold vrf.SecretKey.to_bytes
  have := SEED_BYTES_val
  step*
  · simp [*]
  refine Aeneas.Std.Array.ext _ _ (bytes_injective ?_)
  rw [s3_post2, s_post2, s5_post, s4_post, s2_post, this, set_two (by simp [s1_post]) (by simp), s1_post, bytes_append, ← seed_str, h.1,
    commit_fst]
  refine .trans (congrArg₂ _ ?_ ?_) (List.take_append_drop 16 (bytes b.val))
  · exact str_get (n := 16) (bytes b.val) 0 (by simp)
  · exact ext_bitAt (by simp) fun n hn => by
      have hn : n < 136 := by simpa using hn
      rw [h.2 n hn, Array.val_to_slice, a_post n hn]

/-- The seed and the secret in 33 bytes. -/
def halves (b : Fin 33 → Fin 256) : Vrf.Math.Bits 128 × Keys.Key := (Coded.get (.ofFn b) 0 Fin.val, secretAt (.ofFn b) 16)
theorem halves_bijective : halves.Bijective := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b h => List.ofFn_injective (ext_bitAt (by simp) fun n hn => ?_), by simp⟩
  have hn : n < 264 := by simpa using hn
  simp only [halves, secretAt, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  by_cases c : n < 128
  · simpa only [Coded.get, Nat.mul_zero, zero_add] using congrFun h1 ⟨n, c⟩
  by_cases c : n < 192
  · have := congrFun h2 (n - 128 : ℕ)
    simp only [Coded.get, ZMod.val_natCast] at this
    rwa [show 8 * 16 + (n - 128) % 64 = n by omega] at this
  by_cases c : n < 256
  · have := congrFun h3 (n - 192 : ℕ)
    simp only [Coded.get, ZMod.val_natCast] at this
    rwa [show 8 * (16 + 8) + (n - 192) % 64 = n by omega] at this
  · have := congrFun h4 ⟨n - 256, by omega⟩
    simp only [Coded.get] at this
    rwa [show 8 * (16 + 16) + (n - 256) = n by omega] at this
theorem generates' : Generates := by
  intro _ p H _
  choose f e hf using fun b => spec_imp_exists (secret_from_spec (H := H) b)
  refine ⟨f, fun b => ⟨e b, secret_to (hf b), rfl⟩, fun x => ?_, ?_⟩
  · unfold vrf.SecretKey.Insts.CoreConvertTryFromShared0SliceU8Error.try_from
    step as ⟨r, hr⟩
    cases r with
    | Ok a => simpa [core.result.Result.Insts.CoreOpsTry.branch, e] using ⟨a, hr, rfl⟩
    | Err a => simpa [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using hr
  · let g (u : Vrf.Math.Bits 128 × Keys.Key) : (model (size p)).PK × Keys.Key := (⟨key (commitOf H u.1 u.2), by simp [key]⟩, u.2)
    have : (fun b => (pub (f (arr 33#usize b)).public_key _, secret (f (arr 33#usize b)).key)) =
        g ∘ Equiv.ofBijective _ halves_bijective := funext fun b => by
      obtain ⟨h1, h2⟩ := hf (arr 33#usize b)
      have h2 := h2.secret
      rw [show bytes (arr 33#usize b).val = .ofFn b from bytes_arr 33#usize b] at h1 h2
      refine Prod.ext (Subtype.ext ?_) h2
      rw [h2] at h1
      exact (key_keyAt (pub _ (size p)).2).symm.trans (congrArg key h1)
    rw [keygen_eq, this, ← PMF.map_comp, Common.unif_map_equiv, Common.unif_prod (α := Vrf.Math.Bits 128), PMF.map_bind]
    simp only [PMF.map_comp]
    rfl
end VrfRefine.AsconVrf.Fn
