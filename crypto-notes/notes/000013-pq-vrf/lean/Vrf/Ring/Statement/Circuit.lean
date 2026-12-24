import Vrf.Math.Ascon.Chi
import Vrf.Vole.Statement.Rel
/-! # The function, the selector and the constraints of the Ascon ring VRF (README, sections 2 and 3)

All maps are polynomials over a commutative ring K of characteristic 2. On bits they are the function itself, and over
the proof system's field they are the constraints. Rounds on wires take the form that the code evaluates (Ascon/Chi.lean). -/
namespace Vrf.Ring
open Vrf.Ascon Finset
variable {K : Type} [CommRing K]

/-! ## The selector -/
section Selector
variable {t : ℕ} {c : Fin t → ℕ}
/-- The committed entries: all but the last of each of `t` vectors, of lengths `c a + 1`. -/
abbrev Sel (c : Fin t → ℕ) (K : Type) := (a : Fin t) → Fin (c a) → K
/-- A place of the table: one index in each vector. -/
abbrev Digits (c : Fin t → ℕ) := (a : Fin t) → Fin (c a + 1)
/-- A whole vector. The last entry is one plus the sum of the others. -/
def full (s : Sel c K) (a : Fin t) : Fin (c a + 1) → K := Fin.snoc (s a) (1 + ∑ i, s a i)
/-- Each entry but the first, times the sum of its predecessors. -/
def oneHot (s : Sel c K) (p : Σ a, Fin (c a - 1)) : K :=
  s p.1 ⟨p.2 + 1, by have := p.2.2; omega⟩ * ∑ j with j.val ≤ p.2.val, s p.1 j
/-- The table polynomial T(s). -/
def lookUp (T : Digits c → K) (s : Sel c K) : K := ∑ i, T i * ∏ a, full s a (i a)
/-- The honest selector of a place. -/
def selector (i : Digits c) : Sel c K := fun a j => if i a = j.castSucc then 1 else 0
end Selector
/-- On bits, the constraints hold exactly for the selectors of places, and T gives the entry at that place. -/
def SelectorExact : Prop := ∀ (K : Type) [Field K] [CharP K 2] (t : ℕ) (c : Fin t → ℕ),
  (∀ s : Sel c K, (∀ a j, s a j * s a j = s a j) → ((∀ p, oneHot s p = 0) ↔ ∃ i, s = selector i)) ∧
  ∀ (T : Digits c → K) (i : Digits c), lookUp T (selector i) = T i

/-! ## The function -/
/-- The key: two lanes and a half lane. -/
structure Key (K : Type) where (k1 k2 : Lane K) (k3 : Fin 32 → K)
/-- The half lane, with zeros above. -/
def half (x : Fin 32 → K) : Lane K := fun j => if h : j.val < 32 then x ⟨j.val, h⟩ else 0
/-- The lanes (a, 0, c, 0, b) and (0, 0, 0, a, b). -/
def inLanes (a b c : Lane K) : State K := ![a, 0, c, 0, b]
def outLanes (a b _c : Lane K) : State K := ![0, 0, 0, a, b]
def Key.in (k : Key K) : State K := inLanes k.k1 k.k2 (half k.k3)
def Key.out (k : Key K) : State K := lin (outLanes k.k1 k.k2 0)
/-- F(k, h) = P(h + (k1, 0, k3, 0, k2)) + Λ(0, 0, 0, k1, k2). -/
def asconF (k : Key (ZMod 2)) (h : State (ZMod 2)) : State (ZMod 2) := perm (h + k.in) + k.out
/-- Boxes on a public state plus the key's lanes, as an affine map of k1, k2, k3 and z, which stands for k1 AND k2. -/
def affine (f : (Fin 5 → K) → Fin 5 → K) (lanes : Lane K → Lane K → Lane K → State K) (pub : State K) (k : Key K)
    (z : Lane K) : State K := fun i j =>
  let g := fun u v w : K => layer f (pub + lanes (fun _ => u) (fun _ => v) fun _ => w) i j
  g 0 0 0 + (g 0 0 0 + g 1 0 0) * k.k1 j + (g 0 0 0 + g 0 1 0) * k.k2 j + (g 0 0 0 + g 0 0 1) * half k.k3 j +
    (g 0 0 0 + g 1 0 0 + g 0 1 0 + g 1 1 0) * z j
/-- The state after round 1, and the state after round 11 of a call whose value is public. -/
def afterFirst (h : State K) (k : Key K) (z : Lane K) : State K := lin (affine sbox inLanes (h + const 0) k z)
def beforeLast (v : State K) (k : Key K) (z : Lane K) : State K := affine unbox outLanes (unlin v) k z + const 11
/-- `f` rounds forwards from the state `s` after round `a`, against `b` rounds backwards from `s'`. -/
def gap (a f b : ℕ) (s s' : State K) : State K := chiFwd a f s + chiBack (a + f) b s'
/-- A state as three elements of K, by the weights `β` of 128 bits. -/
def pack (β : Fin 128 → K) (s : State K) (r : Fin 3) : K :=
  ∑ i, ∑ j, if (64 * i.val + j.val) / 128 = r.val then β ⟨(64 * i.val + j.val) % 128, Nat.mod_lt _ (by decide)⟩ * s i j else 0

/-! ## The constraints -/
/-- The public data of a statement: the table of keys, the value and the two hashed points. -/
structure Public (c : Fin 9 → ℕ) (K : Type) where (table : Digits c → State K) (v hKey hIn : State K)
/-- The witness: the key, k1 AND k2, the states after round 6 of both calls and after round 11 of the key's, and the selector. -/
structure Wires (c : Fin 9 → ℕ) (K : Type) where (k : Key K) (z : Lane K) (in6 key6 key11 : State K) (s : Sel c K)
/-- The names of the constraints other than w² + w. -/
inductive Check (c : Fin 9 → ℕ) | product (j : ZMod 64) | gap (g : Fin 4) (i : Fin 5) (j : ZMod 64)
  | oneHot (p : Σ a, Fin (c a - 1)) | key (r : Fin 3)
variable {c : Fin 9 → ℕ}
def Check.at (β : Fin 128 → K) (u : Public c K) (w : Wires c K) : Check c → K
  | .product j => w.z j + w.k.k1 j * w.k.k2 j
  | .gap g i j => (![Ring.gap 1 3 2 (afterFirst u.hIn w.k w.z) w.in6, Ring.gap 6 3 2 w.in6 (beforeLast u.v w.k w.z),
      Ring.gap 1 3 2 (afterFirst u.hKey w.k w.z) w.key6, Ring.gap 6 3 2 w.key6 w.key11] g) i j
  | .oneHot p => Ring.oneHot w.s p
  | .key r => pack β (chiFwd 11 1 w.key11 + w.k.out) r + lookUp (fun i => pack β (u.table i) r) w.s
/-- The honest witness. -/
def Wires.honest (hKey hIn : State K) (k : Key K) (i : Digits c) : Wires c K :=
  ⟨k, k.k1 * k.k2, fwd 0 6 (hIn + k.in), fwd 0 6 (hKey + k.in), fwd 0 11 (hKey + k.in), selector i⟩
/-- The bits of the witness. -/
inductive Wire (c : Fin 9 → ℕ) | k1 (j : ZMod 64) | k2 (j : ZMod 64) | k3 (j : Fin 32) | z (j : ZMod 64)
  | state (g : Fin 3) (i : Fin 5) (j : ZMod 64) | s (p : Σ a, Fin (c a))
def Wires.read (x : Wire c → K) : Wires c K :=
  ⟨⟨fun j => x (.k1 j), fun j => x (.k2 j), fun j => x (.k3 j)⟩, fun j => x (.z j), fun i j => x (.state 0 i j),
    fun i j => x (.state 1 i j), fun i j => x (.state 2 i j), fun a j => x (.s ⟨a, j⟩)⟩
def Wires.write (w : Wires c K) : Wire c → K
  | .k1 j => w.k.k1 j | .k2 j => w.k.k2 j | .k3 j => w.k.k3 j | .z j => w.z j
  | .state g i j => (![w.in6, w.key6, w.key11] g) i j | .s p => w.s p.1 p.2
/-- Public bits, read in K. -/
def Public.map {K' : Type} (φ : K → K') (u : Public c K) : Public c K' :=
  ⟨fun p i j => φ (u.table p i j), fun i j => φ (u.v i j), fun i j => φ (u.hKey i j), fun i j => φ (u.hIn i j)⟩
/-- All constraints, with w² + w for each bit. -/
def constraint [Algebra (ZMod 2) K] (β : Fin 128 → K) (u : Public c (ZMod 2)) : Check c ⊕ Wire c → (Wire c → K) → K
  | .inl n, x => n.at β (u.map (algebraMap _ K)) (.read x)
  | .inr n, x => x n * x n + x n
/-- The lengths at 2^10, less one: (3, 3, 2, …, 2). -/
def c10 : Fin 9 → ℕ := ![2, 2, 1, 1, 1, 1, 1, 1, 1]

/-- **The circuit is exact.** A point over K meets all constraints exactly if it is the honest witness of a key whose public
key stands at the selected place and whose value is `v`. So the key and the place determine every wire. -/
def CircuitExact : Prop := ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (β : Fin 128 → K), LinearIndependent (ZMod 2) β →
  ∀ (c : Fin 9 → ℕ) (u : Public c (ZMod 2)) (x : Wire c → K), (∀ n, constraint β u n x = 0) ↔
    ∃ k i, asconF k u.hKey = u.table i ∧ asconF k u.hIn = u.v ∧
      x = fun n => algebraMap (ZMod 2) K ((Wires.honest u.hKey u.hIn k i).write n)
/-- The constraints have degree 9. -/
def CircuitDegree : Prop := ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (β : Fin 128 → K) (c : Fin 9 → ℕ)
  (u : Public c (ZMod 2)) (n), Vole.LineDeg 9 (constraint β u n)

end Vrf.Ring
