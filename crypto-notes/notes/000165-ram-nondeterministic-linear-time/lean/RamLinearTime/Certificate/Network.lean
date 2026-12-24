import Mathlib

/-! # Blocks that send packets to one another

The values that one block leaves for another are cut into packets of equal length. That makes a computation a small acyclic graph, on
which the paper's coding scheme is a matter of pure combinatorics. An XOR is given by the set of its terms. -/

namespace RamLinearTime

/-- A directed multigraph. Its vertices are blocks, numbered in the order of time, and its edges are packets. -/
structure Network where
  packets : Finset ℕ
  (writer reader : ℕ → ℕ)

/-- The blocks of `S` can be rerun, in the order of time, by someone who has only the XORs. Each packet that they need is either
written by one of them, or is a term of an XOR whose other terms are leftovers of the blocks that have been rerun before. A packet that
is simply listed is an XOR with one term. -/
def Network.Replayable (G : Network) (xors : Finset (Finset ℕ)) (S : Finset ℕ) : Prop :=
  ∀ e ∈ G.packets, G.reader e ∈ S →
    G.writer e ∈ S ∨ ∃ X ∈ xors, e ∈ X ∧ ∀ f ∈ X, f ≠ e → G.writer f ∈ S ∧ G.writer f < G.reader e

end RamLinearTime
