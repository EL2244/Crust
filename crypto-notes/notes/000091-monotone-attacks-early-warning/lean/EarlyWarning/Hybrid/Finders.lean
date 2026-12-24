import EarlyWarning.Correctness.Messages
import EarlyWarning.Programs.Calculus

/-!
# Algorithms that list the secret

All that the reductions use of an algorithm that outputs a list of polynomials is the test whether a given polynomial is on its list.
-/

noncomputable section
namespace EarlyWarning

/-- Given the matrix, the recipient's syndromes, `ct₀` and a polynomial, say whether the polynomial is listed. -/
abbrev Finder := Square × Vectors × Body × Secret → Law Bool

/-- On every input, the list has at most `Q` polynomials on average. -/
def Finder.ListsAtMost (B : Finder) (Q : ℝ) : Prop := ∀ A b body, ∑ P, (B (A, b, body, P)).pr (· = true) ≤ Q

/-- The probability `π₀` that the secret of `KEM_v` is listed. -/
def Finder.finds (B : Finder) (v : ℕ) : ℝ :=
  (unif Square).ex fun A => ((χ v).iid (Fin J)).ex fun e => (unif Secret).ex fun P => ((χ v).iid (Fin J)).ex fun f =>
    (B (A, syndromes A e, bodyOf A (syndromes A e) P f, P)).pr (· = true)

end EarlyWarning
