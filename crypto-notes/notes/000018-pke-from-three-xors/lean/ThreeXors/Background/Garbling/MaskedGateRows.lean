import ThreeXors.Background.Garbling.NetsFromCircuits
import Foundations.Math.Rank
import Foundations.Prob.Hiding
import Foundations.Prob.Plant

/-! # Garbled rows without permute bits

The garbling that makes the labels of the hint problem shallow (Lemma 16.10). Its evaluator knows the value of every
gate, so the rows are indexed by values and need no permuting. The message of a row is masked by two one-time pads,
under the keys of the two predecessors for these values (`masked`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys

/-- A row: a gate, and a value for each of its two predecessors. -/
abbrev Row (Γ : Type) : Type := Γ × F2 × F2

variable {X I Γ O K M : Type} [AddCommGroup M] (N : Net X I Γ O) (pad : K → Row Γ × F2 → M)

/-- The message of a row plus two pads, under the keys of the predecessors for the values in that row. -/
def masked (key : I ⊕ Γ → F2 → K) (msg : Row Γ → M) (τ : Row Γ) : M :=
  msg τ + pad (key (N.left τ.1) τ.2.1) (τ, 0) + pad (key (N.right τ.1) τ.2.2) (τ, 1)

/-- The active row of the gate w, when the nodes have the values ν. -/
def activeRow (ν : I ⊕ Γ → F2) (w : Γ) : Row Γ := (w, ν (N.left w), ν (N.right w))

end Pke.Keys
