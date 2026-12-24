import VrfRefine.AsconVrfHash.Proof.Digests
import VrfRefine.AsconVrfHash.Proof.Ciphers
/-! # The module meets the laws of the outside calls -/
namespace VrfRefine.AsconVrfHash
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Fips204.Keccak ascon_vrf_hash Vrf.Vole Vrf.Symmetric.Coded
open VrfRefine.Primitives VrfRefine.Vole
open Vrf.Math (bit)
open Faest (aes)
open AsconVrf (text bits blk)
open Cipher (num)

theorem Reads.bits {N : Usize} {u x} {r : Array U8 N} (h : Reads u x r) {n} (l : n ≤ 8 * N.val) :
    bits n r = start n (shake256 (string (u, x))) := by
  funext i
  have := i.2
  rw [AsconVrf.bits, h, Vrf.Symmetric.Coded.get, bitAt, List.getD_eq_getElem _ _ (by simp [Refine.Mldsa.read]; omega)]
  simp [Refine.Mldsa.read, start]
theorem vec_eq {n : ℕ} {x : Bits (Fin n)} {v : BitVec n} (h : ∀ i, x i = bit v.toNat i) : vec x = v :=
  vec_ext fun i => (bit_ofBits x i).trans (h i)
theorem vec_blk (x : U128) : vec (blk x) = x.bv := vec_eq fun _ => rfl
theorem vec_num (a : U128) (i : ℕ) : vec (num (a.val ^^^ i)) = a.bv ^^^ .ofNat 128 i := vec_eq fun j => by
  rw [BitVec.toNat_xor, Vrf.Math.bit_xor, BitVec.toNat_ofNat, bit_mod, if_pos j.2]; exact Vrf.Math.bit_xor ..
theorem vec_bits (k : Array U8 32#usize) : vec (bits 256 k) = .ofNat 256 (Rust.number (bytes k.val)) := vec_eq fun j => by
  rw [BitVec.toNat_ofNat, bit_mod, if_pos j.2, bit_number]; simp [bits, Vrf.Symmetric.Coded.get]
theorem blk_cipher {n k x} {y : U128} (h : y.bv = aes n (vec k) (vec x)) : blk y = cipher n k true x :=
  funext fun i => congrArg (fun v : BitVec 128 => bit v.toNat i.val) h
theorem map_cipher {n k} {α : Type} {l : List α} {y : List U128} {f : α → BitVec 128} {g : α → Cipher.Blk} (e : ∀ a, vec (g a) = f a)
    (h : y.map (·.bv) = l.map fun a => aes n (vec k) (f a)) : y.map blk = l.map fun a => cipher n k true (g a) := by
  have := congrArg (List.map fun (v : BitVec 128) (i : Fin 128) => bit v.toNat i.val) h
  rw [List.map_map, List.map_map] at this
  refine this.trans (List.map_congr_left fun a _ => ?_)
  rw [Function.comp, ← e]; rfl
theorem woven {r : Array U8 256#usize} {f : Fin 8 → ℕ → Fin 256}
    (h : ∀ q < 4, ∀ i : Fin 8, ∀ j < 8, (bytes r.val).getD (64 * q + 8 * i + j) 0 = f i (8 * q + j)) :
    bytes r.val = weave fun i => start 256 (f i) := by
  refine eq_put ?_ (by simp) ?_ fun k hk e => (e (⟨k % 512 / 64, by omega⟩, ⟨64 * (k / 512) + k % 64, by omega⟩) (by dsimp only; omega)).elim
  · rintro ⟨a, b⟩ ⟨c, d⟩ e
    have := a.2; have := c.2
    dsimp only at e
    exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  · rintro ⟨i, k⟩ -
    have := k.2
    have e := h (k / 64) (by omega) i (k % 64 / 8) (by omega)
    dsimp only
    rw [bitAt, show (512 * (k.val / 64) + 64 * i.val + k.val % 64) / 8 = 64 * (k.val / 64) + 8 * i.val + k.val % 64 / 8 by omega, e, start,
      show 8 * (k.val / 64) + k.val % 64 / 8 = k.val / 8 by omega]
    exact congrArg (bit _) (by omega)
theorem joins : Joins := fun s => ⟨letI := crate; {
  Keyed128 c k := Keyed U128.bv c (aes 128 (vec k))
  Keyed256 c k := Keyed U128.bv c (aes 256 (vec k))
  point a := spec_mono (digests.point a) fun _ h => h.bits (by simp)
  first a := spec_mono (digests.first a) fun _ h => h.bits (by simp)
  second a := spec_mono (digests.second a) fun _ h => h.bits (by simp)
  input k x := spec_mono (digests.input k x) fun _ h => h.bits (by simp)
  output k x y := spec_mono (digests.output k x y) fun _ h => h.bits (by simp)
  salt a k x y := spec_mono (digests.salt a k x y) fun _ h => h.bits (by simp)
  coins a δ := spec_mono (digests.coins a δ) fun _ h => h.bits (by simp)
  one a d m := spec_mono (digests.one a d m) fun _ h => h.bits (by simp)
  two a m := spec_mono (digests.two a m) fun _ h => h.bits (by simp)
  three a m := spec_mono (digests.three a m) fun _ h => h.bits (by simp)
  delta a i := spec_mono (digests.delta a i) fun _ h => h.bits (by cases s <;> decide)
  digest x _ := spec_mono (digests.digest x) fun _ h => woven h
  key128 k := by rw [vec_blk]; exact aes128_spec _ k rounds
  one128 c k x h := spec_mono (encrypt_spec _ c x rounds h) fun _ e => blk_cipher (by rwa [vec_blk])
  all128 c k x h := spec_mono (all128 c h x) fun _ e => map_cipher vec_blk e
  key256 k := by rw [vec_bits]; exact key256 k
  one256 c k x h := spec_mono (encrypt_spec _ c x rounds h) fun _ e => blk_cipher (by rwa [vec_blk])
  eight256 c k a h := spec_mono (counters c h a) fun _ e => map_cipher (vec_num a) e
  stream c k a n _ h := spec_mono (stream c h a n) fun _ e => map_cipher (vec_num a) e }⟩
end VrfRefine.AsconVrfHash
