import Vrf.Transparency.Statement.Pieces
import Vrf.Transparency.Statement.AsconNets
/-! # Ascon's key commitment and direct calls (ref.py, class Ascon; rust/src/ascon/constraints.rs)

`long` selects the keys of 136 bits. The S-boxes are in the form of `Vrf.Ascon`. -/
noncomputable section
namespace Vrf.Transparency
open Vrf.Vole Vrf.Ascon Vrf.Math Nets F320 Function
variable (K : Type) [Field K] [Algebra F2 K] (S : Type) (long : Bool)
/-- The first S-boxes on a public state `c` plus the key: affine in `k₁, k₂, k₃` and `z`, which stands for `k₁k₂`. -/
def entry {A : Type} [CommRing A] (c : State A) (k : ℕ → Lane A) (z : Lane A) : State A := fun i j =>
  let g (u v w : A) := sbox (column c j + if long then ![u, 0, w, 0, v] else ![w, u, v, 0, 0]) i
  g 0 0 0 + (g 1 0 0 + g 0 0 0) * k 0 j + (g 0 1 0 + g 0 0 0) * k 1 j + (g 1 1 0 + g 1 0 0 + g 0 1 0 + g 0 0 0) * z j +
    (g 0 0 1 + g 0 0 0) * k 2 j
/-- The 640 constraints for `y = E_k(h)` through the middle state `m`. -/
def asconCheck {A : Type} [CommRing A] (h y : State A) (k : ℕ → Lane A) (z : Lane A) (m : State A) : Bool → State A
  | false => fwd 1 3 (Ascon.lin (entry long (h + const 0) k z)) + back 4 2 m
  | true => fwd 6 3 m + back 9 2 (last y (k 0, k 1) z)
/-- The string of a key is `k`, `k₁k₂` and one middle state (512 or 520 bits), and each call adds a middle state (320 bits). -/
def asconKeys : Keys K (KeyBit long → F2) (Alternating.Pub S F320) F320 F320 :=
  let check (h y : F320) (x : KeyBit long ⊕ ZMod 64 ⊕ Bit → K) (m : State K) (n : Bool × Bit) : K :=
    asconCheck long (map (algebraMap F2 K) (lanes h)) (map (algebraMap F2 K) (lanes y)) (word (x ∘ .inl)) (fun j => x (.inr (.inl j)))
      m n.1 n.2.1 n.2.2
  { X := KeyBit long ⊕ ZMod 64 ⊕ Bit
    M := Bit
    J := KeyBit long
    NK := ZMod 64 ⊕ Bool × Bit
    NC := Bool × Bit
    opens p k := E k p.h = p.c
    label k p := label E ⟨p.odd, k, p.α, p.β⟩
    keyCheck p
      | .inl j, x => word (x ∘ .inl) 0 j * word (x ∘ .inl) 1 j + x (.inr (.inl j))
      | .inr n, x => check p.h p.c x (fun i j => x (.inr (.inr (i, j)))) n
    keyBit j x := x (.inl j)
    check p a n x m := check (asconCall p a).1 (asconCall p a).2 x (curry m) n
    bits := id
    key x := x ∘ .inl
    fill p k := Sum.elim k (Sum.elim (word k 0 * word k 1) (uncurry (fwd 0 6 (lanes p.h + keyIn k))))
    mid p k a := uncurry (fwd 0 6 (lanes (asconCall p a).1 + keyIn k)) }
/-- Ascon's constraints are exact, of degree 9, and one value of `H(seed)` at most has an honest string that is zero. -/
def AsconExact : Prop := ∀ (K S : Type) [Field K] [Algebra F2 K] (long : Bool), (asconKeys K S long).Exact 9 ∧
  ∃ h, ∀ p k, (asconKeys K S long).fill p k = 0 → p.h = h
end Vrf.Transparency
