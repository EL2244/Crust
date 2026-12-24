import Vrf.Symmetric.Rows.Statement.Row
import Vrf.Symmetric.Keys.Statement.Stages
import Vrf.Math.Ascon.Statement
/-! # Ascon's 128-bit form

designs/d-symmetric/README.md, section 3; the class Ascon of ref.py. -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Common Vrf.Core Vole
variable {K A : Type} {ℓ : ℕ}

/-- Wire j, or zero. -/
def wire [Zero A] (x : Fin ℓ → A) (j : ℕ) : A := if h : j < ℓ then x ⟨j, h⟩ else 0

namespace Ascon128
open Vrf.Ascon
abbrev Block := State F2
def lane [Zero A] (x : Fin ℓ → A) (a : ℕ) : Lane A := fun j => wire x (a + j.val)
def state [Zero A] (x : Fin ℓ → A) (a : ℕ) : State A := fun i => lane x (a + 64 * i.val)
/-- The first 128 wires as two lanes. -/
def key [Zero A] (x : Fin ℓ → A) : Key A := (lane x 0, lane x 64)
/-- Bit n of a state. -/
def flat (s : State A) (n : ℕ) : A := s (Fin.ofNat 5 (n / 64)) n
variable [Field K] [Algebra F2 K]
/-- The lane at wire a is k₁ AND k₂. -/
def product (a : ℕ) (x : Fin ℓ → K) (j : ZMod 64) : K := (key x).1 j * (key x).2 j + lane x a j
/-- y = F(k, h), with k₁ AND k₂ at wire a and the middle state at wire b. -/
def meets (h y : Block) (a b : ℕ) (x : Fin ℓ → K) (c : Bool × Fin 5 × ZMod 64) : K :=
  call (fun i j => algebraMap F2 K (h i j)) (fun i j => algebraMap F2 K (y i j)) (key x) (lane x a) (state x b) c.1 c.2.1 c.2.2
variable (In : Type)

/-- The hash of seeds and the hash of inputs. -/
abbrev Hash := Blk ⊕ (Blk × Block) × In
/-- The 128-bit form: the public key is a seed with F(k, H(seed)). The wires are k, k₁ AND k₂, and the middle states of the key's
call and of the value's. -/
abbrev short : Direct (fun _ : Hash In => Block) 704 where
  PK := Blk × Block
  Key := Blk
  In := In
  Val := Block
  D := Block
  H := Block
  keygen := do let s ← sample (unif Blk); let k ← sample (unif Blk); let c ← Common.call (.inl s); pure ((s, F (key k) c), k)
  read pk := Common.call (.inl pk.1)
  point pk x := Common.call (.inr (pk, x))
  plain := ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩
  opens pk d k := F (key k) d = pk.2
  fn k := F (key k)
  witness s k n := if n.val < 128 then wire k n else if n.val < 192 then ((key k).1 * (key k).2) n.val
    else if n.val < 512 then flat (middle (key k) s.d) (n - 192) else flat (middle (key k) s.h) (n - 512)
  offset := id
  head _ _ i := (if_pos i.2).trans (dif_pos i.2)
def shortCircuit (K : Type) [Field K] [Algebra F2 K] : Circuit K (short In).St (128 + 704) where
  NQ := ZMod 64
  NH := Bool × Bool × Fin 5 × ZMod 64
  quad _ c x := product 128 x c
  high s c x := if c.1 then meets s.h s.y 128 512 x c.2 else meets s.d s.pk.2 128 192 x c.2
/-- **The circuit has degree 9 and is exact,** on 832 wires. -/
def Exact : Prop := ∀ (In K : Type) [Field K] [Algebra F2 K], (short In).Exact (shortCircuit In K) 9 ∧ (short In).Opens
end Ascon128
end Vrf.Symmetric.Rows
