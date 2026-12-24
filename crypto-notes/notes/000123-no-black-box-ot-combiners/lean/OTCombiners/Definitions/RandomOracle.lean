import OTCombiners.Definitions.Combiners
/-!
# Combiners in the random oracle model

This is the model of Remark 7.2. The combiner, the adversary and the reduction may query a random function `H` from
strings to bits, which the candidates do not use. They are chosen before `H`, and probabilities are taken over it. The
reduction runs the adversary one query at a time and may answer as it likes, so it can program the oracle and rewind.
-/
noncomputable section
namespace OTCombiners
open Complexity Shared MeasureTheory

variable {m : ℕ} {s : Shape}

/-- The distribution of the random oracle: an independent uniform bit for each string. -/
def randomH : Measure (Bitstring → Bool) := .infinitePi fun _ => ProbabilityTheory.uniformOn Set.univ

/-- An adversary that makes polynomially many queries to `H`, of polynomial length, and takes any amount of time. -/
structure HashAdversary extends OracleAlgorithm View Bitstring Bool Bool where
  few : ∃ q, PolyBounded q ∧ ∀ v, rounds v ≤ q v.κ ∧ ∀ answers, (query v answers).length ≤ q v.κ

/-- The adversary as an oracle: given a view and the answers so far, it returns 1 and its next query, or 0 and its
guess. -/
def HashAdversary.step (Z : HashAdversary) : View × List Bool → Bitstring
  | (v, answers) => if answers.length < Z.rounds v then true :: Z.query v answers else [false, Z.output v answers]

/-- The candidates and `H` as one oracle. -/
def callOrHash (candidates : Fin m → OT s) (H : Bitstring → Bool) : Call m ⊕ Bitstring → Bitstring :=
  Sum.elim (call candidates) fun v => [H v]

/-- The protocol and the adversary depend on `H`, and the adversary breaks the protocol on average over `H`. (In both
uses below the integral exists: see `Sanity/Integrable.lean`.) -/
def BrokenOverH (P : (Bitstring → Bool) → OT s) (p : Party) (Z : (Bitstring → Bool) → View → Bool) : Prop :=
  NonNegligible fun κ => ∫ H, (P H).advantage p (Z H) κ + (P H).error κ ∂randomH

open Classical in
/-- The candidates that some reduction breaks, with oracle access to the candidates, to `H` and to the steps of `Z`. -/
def brokenOverH (candidates : Fin m → OT s) (Z : HashAdversary) : Finset (Fin m) :=
  Finset.univ.filter fun j => ∃ (p : Party) (R : Reduction ((Call m ⊕ Bitstring) ⊕ View × List Bool)),
    BrokenOverH (fun _ => candidates j) p fun H => R.run (Sum.elim (callOrHash candidates H) Z.step)

/-- `C` is a fully black-box `(𝒜, ℬ)`-combiner for candidates of shape `s`, in the random oracle model. -/
structure IsHashCombiner (𝒜 ℬ : Set (Finset (Fin m))) (s : Shape) (C : Construction (Call m ⊕ Bitstring)) : Prop where
  fast : C.IsPolyTime
  secure : ∀ candidates : Fin m → OT s, (∀ j, (candidates j).IsCorrect) → ∀ Z : HashAdversary,
    (BrokenOverH (fun H => C.run (callOrHash candidates H)) .alice Z.run → brokenOverH candidates Z ∉ 𝒜) ∧
    (BrokenOverH (fun H => C.run (callOrHash candidates H)) .bob Z.run → brokenOverH candidates Z ∉ ℬ)

end OTCombiners
