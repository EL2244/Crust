import Mathlib
import Standards.Sp800232
/-! # Ascon's permutation, and its rounds as polynomials

The permutation is that of SP 800-232 in note 000014. The rounds are those of designs/d-symmetric/ref.py, on states over any
commutative ring K, which is meant to have characteristic 2. On bits (K = ZMod 2) they are the standard's rounds. Over a larger K
they are the multilinear forms that ref.py's constraints evaluate. -/
namespace Vrf.Ascon
open Standards.Sp800232 (Words Ascon_p SBOX p p_C p_S p_L c)
variable {K : Type} [CommRing K]

abbrev Lane (K : Type) := ZMod 64 → K
/-- s i j is bit j of lane i. -/
abbrev State (K : Type) := Fin 5 → Lane K
/-- The S-box on a column, of degree 2. -/
def sbox (x : Fin 5 → K) : Fin 5 → K := ![
  x 0 + x 1 + x 0 * x 1 + x 2 + x 1 * x 2 + x 3 + x 1 * x 4,
  x 0 + x 1 + x 2 + x 1 * x 2 + x 3 + x 1 * x 3 + x 2 * x 3 + x 4,
  1 + x 1 + x 2 + x 4 + x 3 * x 4,
  x 0 + x 1 + x 2 + x 3 + x 0 * x 3 + x 4 + x 0 * x 4,
  x 1 + x 0 * x 1 + x 3 + x 4 + x 1 * x 4]
/-- Its inverse on bits, of degree 3. -/
def unbox (x : Fin 5 → K) : Fin 5 → K := ![
  1 + x 1 + x 0 * x 1 + x 2 + x 3 + x 2 * x 3 + x 0 * x 2 * x 3 + x 0 * x 3 * x 4 + x 1 * x 3 * x 4 + x 2 * x 3 * x 4,
  x 0 + x 1 + x 0 * x 2 + x 2 * x 3 + x 4 + x 0 * x 2 * x 4,
  1 + x 0 + x 1 + x 2 + x 0 * x 2 + x 1 * x 2 + x 0 * x 1 * x 2 + x 1 * x 3 + x 0 * x 1 * x 3 + x 2 * x 3 + x 4 + x 2 * x 4 +
    x 0 * x 2 * x 4 + x 1 * x 2 * x 4 + x 3 * x 4 + x 1 * x 3 * x 4,
  x 1 + x 0 * x 2 + x 1 * x 2 + x 3 + x 4 + x 1 * x 4 + x 2 * x 4 + x 0 * x 2 * x 4 + x 1 * x 2 * x 4,
  x 0 * x 1 + x 0 * x 2 + x 1 * x 2 + x 3 + x 2 * x 3 + x 0 * x 2 * x 3 + x 2 * x 4 + x 0 * x 2 * x 4 + x 1 * x 2 * x 4 +
    x 2 * x 3 * x 4]
def column (s : State K) (j : ZMod 64) : Fin 5 → K := fun i => s i j
/-- A box on each of the 64 columns. -/
def layer (f : (Fin 5 → K) → Fin 5 → K) (s : State K) : State K := fun i j => f (column s j) i
/-- The two rotations of each lane. -/
def turns : Fin 5 → ZMod 64 × ZMod 64 := ![(19, 28), (61, 39), (1, 6), (10, 17), (7, 41)]
/-- Each lane plus its two rotations to the right, by e times the usual amounts. For e = 2^k this is Λ^e. -/
def spread (e : ZMod 64) (s : State K) : State K := fun i j => s i j + s i (j + e * (turns i).1) + s i (j + e * (turns i).2)
/-- The linear layer Λ. -/
def lin (s : State K) : State K := spread 1 s
/-- Λ^63, the inverse of Λ. -/
def unlin (s : State K) : State K := spread 1 (spread 2 (spread 4 (spread 8 (spread 16 (spread 32 s)))))
/-- The standard's constant of round r, for r = 0, …, 11, as a word and as a state. -/
def rc (r : ℕ) : BitVec 64 := if h : r < 12 then c 12 ⟨r, h⟩ else 0
def const (r : ℕ) : State K := fun i j => if i = 2 ∧ (rc r).getLsbD j.val then 1 else 0
def round (r : ℕ) (s : State K) : State K := lin (layer sbox (s + const r))
def unround (r : ℕ) (s : State K) : State K := layer unbox (unlin s) + const r
/-- The rounds a, a + 1, …, a + n − 1. -/
def fwd (a : ℕ) : ℕ → State K → State K
  | 0, s => s
  | n + 1, s => round (a + n) (fwd a n s)
/-- The rounds a + n − 1, …, a undone. -/
def back (a : ℕ) : ℕ → State K → State K
  | 0, s => s
  | n + 1, s => back a n (unround (a + n) s)

/-! ## The permutation -/
/-- The standard's string of 320 bits, and back. Bit j of lane i is at place 64i + j. -/
def string (s : State (ZMod 2)) : Standards.Sp800232.State := .ofFn fun n => s (.ofNat 5 (n / 64)) n.val = 1
def ofString (S : Standards.Sp800232.State) : State (ZMod 2) := fun i j =>
  if S[64 * i.val + j.val]'(by have := j.val_lt; omega) then 1 else 0
/-- The permutation P is Ascon-p[12]. -/
@[irreducible] def perm (s : State (ZMod 2)) : State (ZMod 2) := ofString (Ascon_p 12 (string s))

/-! ## The 128-bit keyed function -/
abbrev Key (K : Type) := Lane K × Lane K
/-- The key in lanes a and a + 1. -/
def put (a : Fin 5) (k : Key K) : State K := fun i => if i = a then k.1 else if i = a + 1 then k.2 else 0
/-- F(k, h) = P(h + (0, k, 0, 0)) + Λ(0, 0, 0, k). -/
def F (k : Key (ZMod 2)) (h : State (ZMod 2)) : State (ZMod 2) := perm (h + put 1 k) + lin (put 3 k)
/-- The state after six rounds. -/
def middle (k : Key K) (h : State K) : State K := fwd 0 6 (h + put 1 k)
/-- Boxes on a public state c plus the key in lanes a and a + 1: affine in k₁, k₂ and z, which stands for k₁k₂. -/
def keyed (f : (Fin 5 → K) → Fin 5 → K) (a : Fin 5) (c : State K) (k : Key K) (z : Lane K) : State K := fun i j =>
  let g := fun u v : K => layer f (c + put a (fun _ => u, fun _ => v)) i j
  g 0 0 + (g 1 0 + g 0 0) * k.1 j + (g 0 1 + g 0 0) * k.2 j + (g 1 1 + g 1 0 + g 0 1 + g 0 0) * z j
/-- The state after the first round, and the state before the last one, both affine in (k, z). -/
def first (h : State K) (k : Key K) (z : Lane K) : State K := lin (keyed sbox 1 (h + const 0) k z)
def last (y : State K) (k : Key K) (z : Lane K) : State K := keyed unbox 3 (unlin y) k z + const 11
/-- The 640 constraints of degree 9 for y = F(k, h), with m the middle state: both halves meet in their middles. -/
def call (h y : State K) (k : Key K) (z : Lane K) (m : State K) : Bool → State K
  | false => fwd 1 3 (first h k z) + back 4 2 m
  | true => fwd 6 3 m + back 9 2 (last y k z)
/-- The 320 constraints of degree 81 with no middle state: six more rounds forwards meet four more backwards. -/
def meet (h y : State K) (k : Key K) (z : Lane K) : State K := fwd 1 6 (first h k z) + back 7 4 (last y k z)

/-- A 64-bit word as a lane of bits. -/
def lane (x : BitVec 64) : Lane (ZMod 2) := fun j => if x.getLsbD j.val then 1 else 0
/-- The S-box of the standard. -/
def Table : Prop := ∀ x, let bits := fun (y : _root_.Vector Bool 5) (i : Fin 5) => if y[i] then (1 : ZMod 2) else 0
  sbox (bits x) = bits (SBOX x)
/-- States of bits and strings correspond one to one. -/
def Strings : Prop := (∀ s, ofString (string s) = s) ∧ ∀ S, string (ofString S) = S
/-- A map of the standard on five words, as a map on states of bits. -/
def onBits (f : Words → Words) (s : State (ZMod 2)) : State (ZMod 2) :=
  ofString (Standards.Sp800232.state (f (Standards.Sp800232.words (string s))))
/-- On bits, the layers and the rounds are those of the standard. -/
def Layers : Prop := ∀ s, layer sbox s = onBits p_S s ∧ lin s = onBits p_L s ∧
  ∀ r : Fin 12, s + const r = onBits (p_C (c 12 r)) s ∧ round r s = onBits (p (c 12 r)) s
/-- On bits, the last n of the twelve rounds are Ascon-p[n], and all twelve are P. -/
def Standard : Prop := (∀ n (h : 1 ≤ n ∧ n ≤ 12) s, fwd (12 - n) n s = ofString (Ascon_p n (string s))) ∧ ∀ s, fwd 0 12 s = perm s
/-- The initial state of Ascon-Hash256 (NIST SP 800-232). -/
def Vector : Prop := perm ![lane 0x0000080100cc0002, lane 0, lane 0, lane 0, lane 0] =
  ![lane 0x9b1e5494e934d681, lane 0x4bc3a01e333751d2, lane 0xae65396c6b34b81a, lane 0x3c7fd4a4d56a4db3, lane 0x1a5c464906c5976d]
/-- On bits, back undoes fwd, and the reverse. -/
def Inverse : Prop := ∀ (a n : ℕ) (s : State (ZMod 2)), back a n (fwd a n s) = s ∧ fwd a n (back a n s) = s
/-- On bits with z = k₁k₂, the constraints hold exactly for the true value and the true middle state. -/
def CallExact : Prop := ∀ (h y m : State (ZMod 2)) (k : Key (ZMod 2)),
  (∀ b, call h y k (k.1 * k.2) m b = 0) ↔ y = F k h ∧ m = middle k h
def MeetExact : Prop := ∀ (h y : State (ZMod 2)) (k : Key (ZMod 2)), meet h y k (k.1 * k.2) = 0 ↔ y = F k h
end Vrf.Ascon
