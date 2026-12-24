import Shared.ProofSystems.Algebraic.AlekhnovichRazborov
import Shared.ProofSystems.Algebraic.Soundness
/-!
# The degree bound for formal polynomials

Reading each line as a function on the cube turns a derivation in polynomial calculus into a multilinear one of no larger
degree. So the bound of Alekhnovich and Razborov holds for polynomial calculus with the Boolean axioms written out.
-/
noncomputable section
namespace ProofSystems.PolynomialCalculus
open MvPolynomial
variable {V : Type} [DecidableEq V] {K : Type} [Field K] {Φ : CNF V} {d : ℕ}

theorem RefutableInDegree.derives (h : RefutableInDegree (Φ.equations K) d) : Derives K Φ d 1 := by
  obtain ⟨lines, ⟨derivation, one⟩, degree⟩ := h
  refine Derives.congr (derivation.forall_mem_within (P := fun p => Derives K Φ d fun x => eval (cubePoint x) p) ?_ 1 one)
    (by simp)
  intro premises p rule hp _ ih
  have low {f : (V → Bool) → K} (e : ∀ x, f x = eval (cubePoint x) p) : HasCubeDegreeLE f d := ⟨p, degree p hp, e⟩
  cases rule with
  | given h =>
    cases h with
    | @clause A hA =>
      have e (x : V → Bool) : A.falsity K x = eval (cubePoint x) (A.polynomial K) := by
        by_cases h : A.Holds x <;> simp [Clause.eval_polynomial, Clause.falsity, h]
      exact Derives.congr (.clause hA (low e)) e
    | boolean v => exact Derives.congr .zero fun x => by cases h : x v <;> simp [cubePoint, h]
  | combine a b p q => exact Derives.congr (.combine a b (ih p (by simp)) (ih q (by simp))) (by simp)
  | multiply v p =>
    have e (x : V → Bool) : (coordinate K v * fun x => eval (cubePoint x) p) x = eval (cubePoint x) (X v * p) := by
      rw [map_mul, eval_X]; rfl
    exact Derives.congr (.multiply v (ih p (by simp)) (low e)) e

/-- **Alekhnovich and Razborov.** If any `s ≤ r` clauses have at least `c s` boundary variables, then polynomial calculus,
over any field, has no refutation of degree at most `c r / 2 - 1`. -/
theorem not_refutableInDegree [Fintype V] {r c : ℝ} (hΦ : Φ.BoundaryExpands r c) (hr : 1 ≤ r)
    (hd : (d : ℝ) + 1 ≤ c * r / 2) : ¬RefutableInDegree (Φ.equations K) d :=
  fun h => not_derives_one hΦ hr hd h.derives

end ProofSystems.PolynomialCalculus
