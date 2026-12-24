import EKEX.DirectProduct.Potential

/-! # What a view circuit draws before it executes Eve

It is given the view and the bit of one run. With probability 1 - θ it will not answer in any case. -/

noncomputable section
namespace EKEX.Pattern
open Function
variable {P : Protocol} {R : RunModel P} (π : Pattern R) (F : Finset (Fin P.runs)) (views : Fin P.runs → R.View) (o : Fin P.runs) (θ : ℝ)

open Classical in
/-- For a test: the messages, Bob's string, and whether the answer counts. The coins in `J` are uniform. -/
def testInput (ideal J : Finset (Fin P.runs)) (a : P.String) (z : R.View × Bool) : Law ((P.Messages × P.String) × Bool) :=
  (law fun (b : P.String) i => if i ∈ J then b i else update a o z.2 i).bind fun t =>
    (π.messages ideal F (update views o z.1) t).bind fun m =>
      (coin θ).map fun c => ((m, π.key t), decide (c = true ∧ R.Balanced t))

/-- For a predictor: the messages, the target bits, and the sign for its answer. The target bits are drawn given `E`, and the answer
counts with probability `ω t`. -/
def predictorInput (M : ℕ) (E : P.String → Prop) (ω : P.String → ℝ) (z : R.View × Bool) : Law ((P.Messages × P.String) × Option Bool) :=
  ((unif P.String).cond E).bind fun t => (coin (ω t)).bind fun b => (coin θ).bind fun c =>
    (R.actual π.hidden F t).bind fun a => (π.messages ∅ F (update views o z.1) a).map fun m =>
      ((m, t), if R.Even π.hidden M t ∧ b = true ∧ c = true then some (!z.2) else none)

end EKEX.Pattern
