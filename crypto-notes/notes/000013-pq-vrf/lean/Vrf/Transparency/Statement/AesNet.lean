import Faest.Spec.AES
import Vrf.Transparency.Statement.Net
import Vrf.Transparency.Statement.Labels
/-! # The AES rotation circuit of circuits.py

Two decryptions run side by side. The inverse S-box inverts in a tower of quadratic extensions, with 36 AND gates at depth 4. -/
namespace Vrf.Transparency.Nets
open Wire Function
variable {A I T : Type}

/-! ## AES on bits -/
abbrev Place := Fin 16 × Fin 8
abbrev Block := Place → ZMod 2
/-- The bits of a byte, and of a block. -/
def byteBits (b : Faest.B8) (j : Fin 8) : ZMod 2 := if b.val.getLsbD j then 1 else 0
def blockBits (x : BitVec 128) : Block := fun p => if x.getLsbD (8 * p.1 + p.2) then 1 else 0
/-- The key schedule of FIPS 197, as bytes. Its eleven round keys are the circuit's key bits. -/
def expanded (k : BitVec 128) : List Faest.B8 :=
  (Standards.Fips197.KEYEXPANSION 4 (Standards.bytesLE k)).flatten.toList.map Faest.GF.mk
def roundBits (k : BitVec 128) (p : Fin 11 × Place) : ZMod 2 := byteBits ((expanded k).getD (16 * p.1 + p.2.1) 0) p.2.2

/-! ## The inverse S-box -/
/-- The linear map with the columns `c`. -/
def cols [Add A] [Zero A] {n : ℕ} (c : List ℕ) (x : Fin n → A) (o : Fin n) : A :=
  (((List.finRange n).filter fun i : Fin n => (c.getD i 0).testBit o).map x).foldr (· + ·) 0
def lo {m : ℕ} (x : Fin (m + m) → A) : Fin m → A := x ∘ Fin.castAdd m
def hi {m : ℕ} (x : Fin (m + m) → A) : Fin m → A := x ∘ Fin.natAdd m
/-- Karatsuba's operands for products of 2 and 4 bits, and the products from the AND gates `t`. -/
def kar₂ (x : Fin 2 → Wire I T) : Fin 3 → Wire I T := ![x 0, x 1, x 0 + x 1]
def kar₄ (x : Fin (2 + 2) → Wire I T) (g : Fin 3 × Fin 3) : Wire I T := kar₂ (![lo x, hi x, lo x + hi x] g.1) g.2
def prod₂ (t : Fin 3 → Wire I T) : Fin 2 → Wire I T := ![t 0 + t 1, t 2 + t 0]
def prod₄ (t : Fin 3 → Fin 3 → Wire I T) : Fin (2 + 2) → Wire I T :=
  Fin.append (prod₂ (t 0) + cols [2, 3] (prod₂ (t 1))) (prod₂ (t 2) + prod₂ (t 0))
/-- A product of 4 bits, an inversion of 4 bits by three products of 2 bits, and two more products of 4 bits. -/
abbrev BoxTag := Fin 4 × Fin 3 × Fin 3
def unbox : Net (Fin 8) BoxTag (Fin 8) :=
  let t (c : Fin 4) (g g' : Fin 3) : Wire (Fin 8) BoxTag := .and (c, g, g')
  let a : Fin (4 + 4) → _ := cols [117, 244, 247, 79, 56, 53, 211, 253] fun i => input i + bit (byteBits (Faest.byte 0x63) i)
  let s := lo a + hi a
  let e : Fin (2 + 2) → _ := prod₄ (t 0) + (cols [1, 3, 6, 13] s + cols [8, 4, 7, 14] (hi a))
  let s' := lo e + hi e
  let e' := prod₂ (t 1 0) + (cols [1, 3] s' + cols [2, 1] (hi e))
  let n' := ![e' 0 + e' 1, e' 1]
  let n := Fin.append (prod₂ (t 1 1)) (prod₂ (t 1 2))
  { ops := fun τ => ![(kar₄ s τ.2, kar₄ (hi a) τ.2),
      (kar₂ (![s', s', hi e] τ.2.1) τ.2.2, kar₂ (![hi e, n', n'] τ.2.1) τ.2.2),
      (kar₄ s τ.2, kar₄ n τ.2), (kar₄ (hi a) τ.2, kar₄ n τ.2)] τ.1
    out := cols [1, 188, 92, 176, 243, 231, 3, 223] (Fin.append (prod₄ (t 2)) (prod₄ (t 3))) }
def boxLevel (τ : BoxTag) : ℕ := ![1, if τ.2.1 = 0 then 2 else 3, 4, 4] τ.1

/-! ## Decryption -/
abbrev Bytes (A : Type) := Fin 16 → Fin 8 → A
/-- The byte `t` rows further down in the same column. -/
def below (i : Fin 16) (t : ℕ) : Fin 16 := ⟨4 * (i / 4) + (i + t) % 4, by omega⟩
/-- MixColumns, and the map that makes it undo MixColumns when it comes first. -/
def mix (b : Bytes (Wire I T)) : Bytes (Wire I T) := fun i =>
  cols [2, 4, 8, 16, 32, 64, 128, 0x1b] (b i + b (below i 1)) + b (below i 1) + (b (below i 2) + b (below i 3))
def premix (b : Bytes (Wire I T)) : Bytes (Wire I T) := fun i =>
  b i + cols [4, 8, 16, 32, 64, 128, 0x1b, 0x36] (b i + b (below i 2))
abbrev DecIn := Place ⊕ Fin 11 × Place
abbrev DecTag := Fin 10 × Fin 16 × BoxTag
def roundKey (r : ℕ) : Bytes (Wire DecIn DecTag) := fun i j => input (.inr (Fin.ofNat 11 r, i, j))
/-- What enters the box of byte `i` in step `n`, which undoes round `10 - n`. -/
def feedBox (n : ℕ) (s : Bytes (Wire DecIn DecTag)) (i : Fin 16) : Fin 8 → Wire DecIn DecTag :=
  let b := s + roundKey (10 - n)
  (if n = 0 then b else mix (premix b)) (13 * i)
/-- The state after `n` steps. -/
def undone : ℕ → Bytes (Wire DecIn DecTag)
  | 0 => fun i j => input (.inl (i, j))
  | n + 1 => fun i => unbox.use (Fin.ofNat 10 n, i, ·) (feedBox n (undone n) i)
def decrypt : Net DecIn DecTag Place :=
  ⟨fun (n, i, τ) => unbox.place (n, i, ·) (feedBox n (undone n) i) τ, uncurry (undone 10 + roundKey 0)⟩
/-- Row: old label, new label. Keys: both lists of round keys. The constant is `β + β'`. -/
def aesRotation (δ : Block) : Net ((Bool × Place) ⊕ Bool × Fin 11 × Place) (Bool × DecTag) Place :=
  let x (c : Bool) : DecIn → Wire _ (Bool × DecTag) := Sum.elim (fun p => input (.inl (c, p))) fun p => input (.inr (c, p))
  ⟨fun τ => decrypt.place (τ.1, ·) (x τ.1) τ.2,
    fun o => decrypt.use (false, ·) (x false) o + decrypt.use (true, ·) (x true) o + bit (δ o)⟩
def aesLevel (τ : Bool × DecTag) : ℕ := 4 * τ.2.1 + boxLevel τ.2.2.2

open List in
/-- AES-128 is a permutation `E` for each key, and the circuit accepts exactly the rows of Lemma 1. It has 11,520 AND gates in
40 depths, and takes 2,240 messages on `2^18` rows. -/
def AesRotation : Prop := blockBits.Bijective ∧ ∃ E : BitVec 128 → Equiv.Perm Block,
  (∀ k x, E k (blockBits x) = blockBits (Faest.aes 128 k x)) ∧ ∃ h, let C := Net.circuit aesRotation aesLevel h
  (∀ δ (k : Bool → _) (y : Bool → Block), (C δ).Accepts (fun j => roundBits (k j.1) j.2) (uncurry y) ↔
    (E (k false)).symm (y false) + (E (k true)).symm (y true) + δ = 0) ∧
  (∀ g g' y y', (C (g.β + g'.β)).Accepts (fun j => roundBits (cond j.1 g'.k g.k) j.2) (uncurry (cond · y' y)) ↔
    BlockRotates E g g' y y') ∧
  ∀ δ, (C δ).Shape (replicate 10 [288, 96, 192, 576]).flatten ∧ (C δ).total = 11520 ∧ (C δ).messages 18 = 2240

end Vrf.Transparency.Nets
