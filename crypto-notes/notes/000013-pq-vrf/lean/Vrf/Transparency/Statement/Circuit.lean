import Mathlib.Data.ZMod.Basic
/-! # Circuits of the list proof (proofs.md, section 1)

Public row bits, key bits, XOR gates and AND gates. The code's XOR gates have two operands; here they have any number. -/
namespace Vrf.Transparency

/-- What drives a wire. -/
inductive Gate (R J W : Type) | row (i : R) | key (j : J) | one | xor (l : List W) | and (a b : W)

/-- A circuit with row bits `R`, key bits `J` and wires `W`. Any `depth` with these properties will do, such as the greatest
number of AND gates on a path to the wire. -/
structure Circuit (R J W : Type) where
  gate : W → Gate R J W
  /-- Operands come earlier, so the circuit has no cycle. -/
  rank : W → ℕ
  rank_xor : ∀ n l, gate n = .xor l → ∀ a ∈ l, rank a < rank n
  rank_and : ∀ n a b, gate n = .and a b → rank a < rank n ∧ rank b < rank n
  (depth : W → ℕ) (top : ℕ)
  depth_le : ∀ n, depth n ≤ top
  depth_xor : ∀ n l, gate n = .xor l → ∀ a ∈ l, depth a ≤ depth n
  depth_and : ∀ n a b, gate n = .and a b → depth a < depth n ∧ depth b < depth n
  /-- The AND gates of each depth, numbered. -/
  ands : ℕ → List W
  ands_nodup : ∀ d, (ands d).Nodup
  mem_ands : ∀ d n, n ∈ ands d ↔ (∃ a b, gate n = .and a b) ∧ depth n = d
  out : List W

namespace Circuit
variable {R J W A : Type} (C : Circuit R J W) [CommRing A]
/-- The value of a wire, in `ZMod 2` or in any commutative ring. -/
def val (key : J → A) (row : R → A) (n : W) : A :=
  match _h : C.gate n with
  | .row i => row i
  | .key j => key j
  | .one => 1
  | .xor l => (l.attach.map fun a => val key row a.1).sum
  | .and a b => val key row a * val key row b
termination_by C.rank n
decreasing_by exacts [C.rank_xor n _ _h _ a.2, (C.rank_and n _ _ _h).1, (C.rank_and n _ _ _h).2]
/-- All outputs are zero. -/
def Accepts (key : J → A) (row : R → A) : Prop := ∀ n ∈ C.out, C.val key row n = 0
end Circuit
end Vrf.Transparency
