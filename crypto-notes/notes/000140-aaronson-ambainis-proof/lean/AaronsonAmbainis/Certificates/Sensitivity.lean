import Shared.Algebra.MvPolynomial.Cube
import Shared.LinearAlgebra.Markov
import Shared.Probability.Bernoulli

/-!
# The sensitivity of a bounded polynomial

This is Step 4 of the proof of Lemma 4.2, and the special case of Section 2.1. Switch each bit on with probability `s`. The mean
of a polynomial is then a polynomial in `s`, and the Markov brothers' inequality bounds its slope at `s = 0`.
-/

noncomputable section
namespace AaronsonAmbainis.Certificates
open Finset Polynomial

variable {J : Type} [Fintype J] [DecidableEq J]

/-- No bit is on. -/
def allOff : J → Bool := fun _ => false

/-- Only bit `j` is on. -/
def onlyOn (j : J) : J → Bool := fun k => k = j

/-- A monomial in `|S|` bits has the mean `s ^ |S|`. -/
theorem mean_of_monomial (S : Finset J) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    ((coin s).iid J).ex (fun y => ∏ j ∈ S, cubePoint y j) = s ^ #S := by
  refine (Law.ex_pi_prod_finset (fun _ : J => coin s) S fun _ b => if b then 1 else 0).trans ?_
  simp [ex_coin hs.1 hs.2]

/-- Its gains from single bits add up to the slope of that mean at `s = 0`. -/
theorem slope_of_monomial (S : Finset J) :
    ∑ j, (∏ k ∈ S, cubePoint (onlyOn j) k - ∏ k ∈ S, cubePoint allOff k : ℝ) = (derivative (X ^ #S : ℝ[X])).eval 0 := by
  obtain h | h | h := lt_trichotomy #S 1
  · obtain rfl : S = ∅ := by simpa using h
    simp
  · obtain ⟨k, rfl⟩ := card_eq_one.1 h
    simp [cubePoint, onlyOn, allOff]
  · rw [sum_eq_zero fun j _ => ?_]
    · simp [derivative_X_pow, Nat.sub_ne_zero_of_lt h]
    · obtain ⟨k, hk, ne⟩ := exists_mem_ne h j
      rw [prod_eq_zero hk (by simp [cubePoint, onlyOn, ne]), prod_eq_zero hk (by simp [cubePoint, allOff]), sub_self]

/-- If a polynomial of degree `D` has values in `[0, 1]`, then its gains from switching on single bits add up to at most
`D²`. -/
theorem sum_gains_le {F : (J → Bool) → ℝ} {D : ℕ} (degree : HasCubeDegreeLE F D) (bounded : ∀ y, F y ∈ Set.Icc 0 1) :
    ∑ j, (F (onlyOn j) - F allOff) ≤ D ^ 2 := by
  obtain ⟨c, hc⟩ := hasCubeDegreeLE_iff_exists_sum.1 degree
  let G : ℝ[X] := ∑ S : Finset J with #S ≤ D, C (c S) * X ^ #S
  have degree_G : G.natDegree ≤ D :=
    natDegree_sum_le_of_forall_le _ _ fun S hS => (natDegree_C_mul_X_pow_le _ _).trans (mem_filter.1 hS).2
  have mean (s : ℝ) (hs : s ∈ Set.Icc 0 1) : G.eval s = ((coin s).iid J).ex F := by
    simp [G, funext hc, eval_finsetSum, Law.ex_sum, Law.ex_const_mul, mean_of_monomial _ hs]
  have slope : ∑ j, (F (onlyOn j) - F allOff) = (derivative G).eval 0 := by
    simp only [hc, ← sum_sub_distrib, ← mul_sub]
    rw [sum_comm]
    simp only [G, ← mul_sum, slope_of_monomial, map_sum, eval_finsetSum, derivative_C_mul, eval_mul, eval_C]
  have markov := markov_inequality_Icc (a := 0) (b := 1) (l := 0) (u := 1) (x := 0) degree_G
    (fun s hs => mean s hs ▸ ⟨Law.const_le_ex _ fun y => (bounded y).1, Law.ex_le_const _ fun y => (bounded y).2⟩)
    (by simp)
  exact slope.trans_le ((le_abs_self _).trans (by simpa using markov))

end AaronsonAmbainis.Certificates
