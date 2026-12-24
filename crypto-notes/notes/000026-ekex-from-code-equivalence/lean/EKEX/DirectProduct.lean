import EKEX.DirectProduct.ClassicalLevel
import EKEX.DirectProduct.Threshold

/-! # Guessing all the bits of a batch

The assumption hides the bit of one run only up to a constant: Eve may see it in one run out of a thousand. The key is a hash of
some 300 such bits, and she has to guess them all. This folder shows that her chance of doing so falls exponentially with their
number. The usual hybrid argument would add up the 300 constants and prove nothing.

* **Rare answers** (`RareAnswers`). A procedure that succeeds with probability at most ρ can be amplified 1 / √ρ times. Applied to
  the amplified procedure, the constant bound for one run says that replacing the run by an ideal one changes the chance of success
  by about τ ρ + k √ρ, where k is tiny.
* **Replacement** (`Replacement`). We replace the runs one at a time. The number ρ is the largest chance of success for a fixed view
  of the run, and is bounded by the same recursion. This works for any test, and so for a quantum Eve.
* **A potential** (`Potential`, `PotentialRecursion`). A classical Eve has a list of guesses. Asking for one more bit should halve
  the number of guesses that are still right, or else the list predicts that bit. This gains the last few bits of security. It needs
  independent bits, and `Clipping` and `OneFlip` reconcile those with the limited room in Alice's polynomials.

`Bounds` has both theorems for any numbers. `Verdicts` counts the hidden runs of a batch of eKEX, and `Threshold` computes the
errors of Bob's test, on which that count rests. -/

noncomputable section
namespace EKEX.RunModel.OfEKEX
variable {P : Protocol} {R : RunModel P} {O : Observers} {T : ℝ} (N : R.OfEKEX O)
include N

/-- **One batch against a quantum circuit** with `T` gates. -/
theorem quantum (size : 2 ^ 43 ≤ T ∧ T ≤ 2 ^ 128) {K : P.Messages × P.String → Law Bool}
    (A : O.AmplifiesTest K (40 * T + 2 ^ 92) (2 ^ 17 * T + 2 ^ 135)) {Γ : ℝ} (nonneg : 0 ≤ Γ) (few : Γ ≤ 20 * (T / 2 ^ 10) ^ 2)
    (total : ∀ m, ∑ x, (K (m, x)).pr (· = true) ≤ Γ) :
    (P.batch.ex fun B => if P.Accepts B then (K (B.messages, B.bobString)).pr (· = true) else 0) ≤ Γ / 2 ^ 273 + T / 2 ^ 169 := by
  obtain ⟨least, most⟩ := size
  refine (N.test_le A ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ nonneg total).trans ?_
  have root : √Γ ≤ T / 200 := (Real.sqrt_le_sqrt (by linarith [sq_nonneg T])).trans_eq (Real.sqrt_sq (by linarith))
  rw [add_assoc, ← pow_mul]
  exact add_le_add le_rfl (by linarith [mul_nonneg (sub_nonneg.mpr least) (sub_nonneg.mpr most)])

/-- **One batch against a classical circuit** with `T` gates. -/
theorem classical (size : 2 ^ 43 ≤ T ∧ T ≤ 2 ^ 143) {guesses : P.Messages → Law (List P.String)}
    (A : O.AmplifiesCounts guesses 280 (2.15 * T + 2 ^ 92) (2400 * T + 2 ^ 135))
    (short : ∀ m, ∀ l ∈ (guesses m).support, l.length ≤ T / 2 ^ 10) :
    (P.batch.ex fun B => if P.Accepts B then (guesses B.messages).pr (B.bobString ∈ ·) else 0) ≤ 0.98 * T / 2 ^ 175 := by
  obtain ⟨least, most⟩ := size
  exact (N.guesses_le (scale := T / 2 ^ 143) A ⟨by linarith, by linarith⟩ (fun m l hl => (short m l hl).trans (by linarith))
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).trans (by linarith)

end EKEX.RunModel.OfEKEX
