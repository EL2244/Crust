import TweakableRounds.Patterns.Definitions
import TweakableRounds.Entries.Constraints

/-! # What it means for a pattern to occur in a history -/

noncomputable section
namespace TweakableRounds.Pattern
open Finset Equiv Setting

variable {τ : Setting} {o : Outcome τ} (P : Pattern τ) (h : History o)

/-- The outputs of round `i`, other than the attacker's, through which the states `v` are followed. -/
def outputs (v : τ.ι → ℕ → τ.State) (i : ℕ) : Finset τ.X :=
  ({ℓ ∈ P.J | P.c < i ∧ i ≤ P.start ℓ}.biUnion fun ℓ => blocks (v ℓ i)) \ τ.asked i

/-- The constraint that an assignment induces: the entries of `f` that it uses, and the states from which `Λ` starts. -/
def constraint (T : τ.Layers) (f : ℕ → τ.X → τ.X) (ω : τ.ι × ℕ → τ.State) : Constraint τ where
  Z := P.outputs (P.assignment T f ω)
  input := f
  Λ := P.Λ
  round := P.start
  state ℓ := ω (ℓ, P.start ℓ)

/-- Let the queries in `Λ` start from the states that they have in the history. -/
def pin (ω : τ.ι × ℕ → τ.State) : τ.ι × ℕ → τ.State :=
  fun z => if z.1 ∈ P.Λ ∧ z.2 = P.start z.1 then h.state z.1 z.2 else ω z

/-- The conclusion of Proposition 9.1. The S-boxes `S'` and the states `ω` solve the pattern, and the history is consistent with
the constraint that this solution induces. -/
structure Occurs (S' : τ.SBoxes) (ω : τ.ι × ℕ → τ.State) : Prop where
  solution : P.Solution o.T o.S (P.assignment o.T (fun i => (S' i).symm) ω)
  consistent : (P.constraint o.T (fun i => (S' i).symm) ω).Consistent h
  done : P.Λ ⊆ h.done

variable {P} {v v' : τ.ι → ℕ → τ.State}

theorem mem_outputs {i : ℕ} {b : τ.X} :
    b ∈ P.outputs v i ↔ b ∉ τ.asked i ∧ ∃ ℓ ∈ P.J, P.c < i ∧ i ≤ P.start ℓ ∧ ∃ a, v ℓ i a = b := by
  simp only [outputs, mem_sdiff, mem_biUnion, mem_filter, mem_blocks, and_assoc]
  exact and_comm

theorem Same.outputs_eq (same : P.Same v v') : P.outputs v' = P.outputs v :=
  funext fun i => congrArg (· \ τ.asked i) <| biUnion_congr rfl fun ℓ hℓ => by
    obtain ⟨hℓ, lt, le⟩ := mem_filter.1 hℓ
    rw [same ℓ hℓ i lt.le le]

end TweakableRounds.Pattern
