import QuantumEvenMansour.Basic.Compression
import QuantumEvenMansour.Basic.Chains

/-! # What the rest of the proof needs from the bad keys -/

noncomputable section
namespace QuantumEvenMansour
open scoped BigOperators
variable {ρ X Key σ ι : Type} [Fintype ρ] [DecidableEq ρ] [Fintype X] [DecidableEq X] [AddCommGroup X]
  [Fintype Key] [Nonempty Key]

open Classical in
/-- The projector onto the databases that satisfy `good`. -/
def keep (good : Database ρ X → Prop) (h : Database ρ X → ι → ℝ) : Database ρ X → ι → ℝ :=
  fun I i => if good I then h I i else 0

/-- A rule that says which keys are good for a database. It concerns a family of intervals: interval `s` has the rounds
`round s 0, …, round s (w - 1)` and the keys `key s K`. -/
structure IsGoodRule (w : ℕ) (round : σ → ℕ → ρ) (key : σ → Key → ℕ → X) (t : ℕ) (η : ℝ)
    (good : Key → Database ρ X → Prop) : Prop where
  /-- At the start every key is good. -/
  empty : ∀ K, good K fun _ => ∅
  /-- Few good keys have a long chain at any one point. -/
  few_long : ∀ I, Bounded t I → ∀ s x, ((unif Key).pr fun K => good K I ∧ Long w (fun i => I (round s i)) (key s K) x) ≤ η
  /-- Discarding the bad keys almost commutes with a compression. -/
  commutes : ∀ (ι : Type) [Fintype ι] (h : Database ρ X → ι → ℝ) (x : ι → Option (Point ρ X)), Reachable t h →
    𝔼 K : Key, ∑ I, sqLen (keep (good K) (compressAt x h) I - compressAt x (keep (good K) h) I) ≤ η

end QuantumEvenMansour
