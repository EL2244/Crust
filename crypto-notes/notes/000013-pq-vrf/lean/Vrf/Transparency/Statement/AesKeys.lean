import Vrf.Transparency.Statement.Keyed
import Vrf.Transparency.Statement.Rotatable
import Vrf.Transparency.Main.AesNet
/-! # AES's key commitment and direct calls (ref.py, class Aes, with the byte operations of d-symmetric's ref.py) -/
noncomputable section
namespace Vrf.Transparency.Aes
open Vrf.Vole Nets Function
open Faest hiding Block roundKey
variable {K : Type} [Field K] [Algebra F2 K]

/-! ## Bytes as eight values in K -/
abbrev By (K : Type) := Fin 8 → K
def known (b : B8) : By K := fun j => algebraMap F2 K (byteBits b j)
def unit (i : Fin 8) : B8 := byte (2 ^ i.val)
def bmul (a b : By K) : By K := fun o => ∑ i, ∑ j, a i * b j * known (unit i * unit j) o
/-- The matrix of an additive map, on one byte and on sixteen. -/
def bmap (f : B8 → B8) (x : By K) : By K := fun o => ∑ i, x i * known (f (unit i)) o
def smap (f : (Fin 16 → B8) → Fin 16 → B8) (x : Bytes K) : Bytes K :=
  fun p o => ∑ q, ∑ i, x q i * known (f (fun q' => if q' = q then unit i else 0) p) o
def frob (n : ℕ) : By K → By K := (bmap fun b => b * b)^[n]
/-- `x^254`, of degree 7. -/
def binv (x : By K) : By K :=
  let x3 := bmul x (frob 1 x); frob 1 (bmul (bmul x3 (frob 2 x3)) (frob 4 (bmul x (frob 1 x3))))
/-- `x²v = x`. -/
def half (x v : By K) : By K := bmul (frob 1 x) v + x
def aff (b : B8) : B8 := sboxAffine b + byte 0x63
/-- The linear part of a round after the inversions. -/
def linear (mix : Bool) (s : Fin 16 → B8) : Fin 16 → B8 :=
  let b := fun i => aff (s (5 * i))
  if mix then fun i => byte 2 * b i + byte 3 * b (below i 1) + b (below i 2) + b (below i 3) else b
/-- An element of the subfield of 16 elements, from four values. -/
def norm (c : Fin 4 → K) : By K := fun o => ∑ j, c j * known (byte (![1, 12, 80, 176] j)) o

/-! ## The key schedule, from the key and the 40 inverses -/
def words (k : Bytes K) (h : Fin 10 → Fin 4 → By K) : ℕ → Fin 4 → By K
  | i + 4 => words k h i + if i % 4 = 0 then fun j => bmap aff (h (Fin.ofNat 10 (i / 4)) (j + 1)) + known (byte 0x63) +
      (if j = 0 then known (rcon (i / 4)) else 0) else words k h (i + 3)
  | i => fun j => k (Fin.ofNat 16 (4 * i + j))
/-- The values of a call: two states and sixteen norms (320). Those of a key: the key, the inverses and two calls (1,088). -/
abbrev Mid := Fin 2 × Place ⊕ Fin 16 × Fin 4
abbrev Str := Place ⊕ (Fin 10 × Fin 4 × Fin 8) ⊕ Fin 2 × Mid
def schedule (x : Str → K) : ℕ → Fin 4 → By K := words (curry (x ∘ .inl)) fun r j o => x (.inr (.inl (r, j, o)))
def subkey (x : Str → K) (r : ℕ) : Bytes K := fun p => schedule x (4 * r + p / 4) (Fin.ofNat 4 p)

/-! ## One call -/
def up (x : Str → K) (r : ℕ) (s : Bytes K) : Bytes K :=
  smap (linear (r < 9)) s + (subkey x (r + 1) + fun _ => known (byte 0x63))
def down (x : Str → K) (r : ℕ) (s : Bytes K) : Bytes K :=
  smap (invFun (linear (r < 9))) (s + (subkey x (r + 1) + fun _ => known (byte 0x63)))
/-- The state after round `e - 2` is `s`, and the one after round `e` is `t`. -/
def meet (x : Str → K) (e : ℕ) (s t : Bytes K) (b : Bool) : Bytes K := fun p =>
  let v := down x (e - 2) (binv ∘ down x (e - 1) t) p
  if b then half v (s p) else half (s p) v
/-- The constraints for `y = AES_k(a)`: rounds 1 to 3, 4 to 6 and 7 to 10, the last with a hint for round 8. -/
def check (a y : Block) (x : Str → K) (m : Mid → K) : (Fin 3 × Bool ⊕ Unit) → Bytes K :=
  let pub (z : Block) : Bytes K := fun p o => algebraMap F2 K (z (p, o))
  let mid (i : Fin 2) : Bytes K := fun p o => m (.inl (i, p, o))
  let s₇ := up x 6 (binv ∘ mid 1)
  let v := fun p => bmul (frob 4 (s₇ p)) (norm fun j => m (.inr (p, j)))
  fun | .inl (i, b) => ![meet x 3 (up x 0 (binv ∘ (curry (x ∘ .inl) + pub a))) (mid 0), meet x 6 (up x 3 (binv ∘ mid 0)) (mid 1),
        meet x 10 (up x 7 v) (pub y)] i b
      | .inr _ => fun p => half (s₇ p) (v p)

/-! ## Honest strings -/
def state (k : BitVec 128) (a : Block) (r : ℕ) (p : Fin 16) : B8 :=
  (roundState 4 (expanded k) (bytesOf (spelled.symm a)) r).getD p 0
def sixteenth (b : B8) : B8 := (fun b => b * b)^[4] b
def middle (k : BitVec 128) (a : Block) : Bits Mid
  | .inl (i, p, o) => byteBits (state k a (3 * i + 3) p) o
  | .inr (p, j) => Classical.epsilon (fun c : Fin 4 → F2 =>
      norm (K := F2) c = byteBits ((state k a 7 p * sixteenth (state k a 7 p)) ^ 254)) j
variable (K) {X : Type} (S : Type) (P : Block.Padding X Block)
def keys : Keys K (BitVec 128) (Block.Pub S Block) Block Block where
  X := Str
  M := Mid
  J := Fin 11 × Place
  NK := Fin 10 × Fin 4 × Bool × Fin 8 ⊕ Fin 2 × (Fin 3 × Bool ⊕ Unit) × Place
  NC := (Fin 3 × Bool ⊕ Unit) × Place
  opens a k := aesPerm k (P.r₀ + a.β) = a.c₀ ∧ aesPerm k (P.r₁ + a.β) = a.c₁
  label k a := blockLabel aesPerm ⟨k, a.β⟩
  keyCheck a
    | .inl (r, j, b, o), x =>
      let s := schedule x (4 * r + 3) j; let v := fun o => x (.inr (.inl (r, j, o))); (if b then half v s else half s v) o
    | .inr (i, n, p), x => check (![P.r₀, P.r₁] i + a.β) (![a.c₀, a.c₁] i) x (fun m => x (.inr (.inr (i, m)))) n p.1 p.2
  keyBit j x := subkey x j.1 j.2.1 j.2.2
  check a u n x m := check (u.1 + a.β) u.2 x m n.1 n.2.1 n.2.2
  bits := roundBits
  key x := spelled.symm (x ∘ .inl)
  fill a k := Sum.elim (blockBits k) (Sum.elim (fun (r, j, o) => byteBits ((expanded k).getD (16 * r + 12 + j) 0 ^ 254) o)
    fun (i, m) => middle k (![P.r₀, P.r₁] i + a.β) m)
  mid a k u := middle k (u.1 + a.β)
/-- AES's constraints are exact, of degree 15. -/
def Exact : Prop := ∀ (K X S : Type) [Field K] [Algebra F2 K] (P : Block.Padding X Block), (keys K S P).Exact 15
/-- No honest string is zero, so no public key is refused. -/
def Live : Prop := ∀ (K X S : Type) [Field K] [Algebra F2 K] (P : Block.Padding X Block) a k, (keys K S P).fill a k ≠ 0
end Vrf.Transparency.Aes
