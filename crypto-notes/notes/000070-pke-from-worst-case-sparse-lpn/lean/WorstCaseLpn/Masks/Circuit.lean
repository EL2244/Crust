import WorstCaseLpn.Background.Noise
import WorstCaseLpn.Votes.Circuit

/-! # What the labels need from the masks (Section 3.1)

The key consists of a share of `N` bits for each input wire `o`. Every bit `(o, i)` of the key needs one mask for each slot of its
labels, and a circuit of votes has to compute the product of the mask with the input `o`. A slot is the paper's pair `(l, j)`: a
bit of a label, and one of its encryptions. We take as many encryptions as voters, where the paper has `R`. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Finset

/-- A place for a mask: a bit of the key, and a slot. These are the paper's tuples `ι`. -/
abbrev Place (I : Type) (N : ℕ) (Slot : Type) : Type := (I × Fin N) × Slot

/-- A circuit of votes, with a sum of wires as the output for each place. -/
abbrev MaskCircuit (I K : Type) (B N : ℕ) (Slot : Type) : Type := VoteCircuit I K B × (Place I N Slot → Wire I B → F2)

variable {I K Slot : Type} [Fintype I] [Fintype K] [Fintype Slot] {B N : ℕ}

/-- On some input other than zero, the circuit is `r`-unanimous, and its output at a place `((o, i), s)` is the input `o` times
the mask `θ` of that place. For each coordinate `i` there may be `r` exceptions. -/
def ComputesMasks (r : ℕ) (C : MaskCircuit I K B N Slot) (θ : Place I N Slot → F2) : Prop :=
  Acyclic C.1 ∧ ∃ val, Unanimous r C.1 val ∧ (∃ o, val (.inl o) = 1) ∧
    ∀ i, #{p : I × Slot | C.2 ((p.1, i), p.2) ⬝ᵥ val ≠ val (.inl p.1) * θ ((p.1, i), p.2)} ≤ r

/-- A random circuit of `B` votes computes masks that, with noise of bias `β`, look uniform to attackers who see the circuit. -/
def HasMaskCircuit (I K : Type) [Fintype I] [Fintype K] (r B N : ℕ) (Slot : Type) [Fintype Slot] (β : ℝ) (S : ℕ) (ε : ℝ) : Prop :=
  ∃ 𝒞 : Law (MaskCircuit I K B N Slot × (Place I N Slot → F2)), (∀ p ∈ 𝒞.support, ComputesMasks r p.1 p.2) ∧
    PseudorandomGiven (𝒞.bind fun (C, θ) => (noise (Place I N Slot) β).map fun e => (C, θ + e)) S ε

end WorstCaseLpn
