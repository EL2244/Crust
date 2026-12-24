import ShallowCiphers.Formulas
import ShallowCiphers.Imported.Learners

/-! # Two ways to learn a shallow function

A function that is hard to learn meets both hypotheses of Theorem 4.2(c), because the failure of either one gives a
learner. Neither argument needs the exponent 1/2.

* A natural property tells the Nisan-Wigderson generator of a shallow function from a random table, and a hybrid argument
  turns it into a learner (`LearningIsHard.not_natural`).
* A key is a short witness that some given values of the function are genuine. By Occam's razor, any key that fits enough of
  them predicts nearly all the others (`LearningIsHard.shortWitnesses`).

Both are in `Imported.Learners`. -/

namespace ShallowCiphers

/-- As there is no natural property, pseudorandom formulas exist. -/
theorem LearningIsHard.formulas {σ : ℝ} (hard : LearningIsHard σ) (pos : 0 < σ) : PseudorandomFormulasExist :=
  formulas_iff_no_natural_properties.2 (hard.not_natural pos)

end ShallowCiphers
