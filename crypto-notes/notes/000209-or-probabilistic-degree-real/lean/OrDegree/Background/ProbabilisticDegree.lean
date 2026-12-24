import OrDegree.Background.Cube

/-!
# Using the definition of probabilistic degree

Only the values of a polynomial on the cube matter. So the proofs work with random functions of low degree, and pass to and
from Definition 1.1 through `pdeg_le` and `exists_optimal`.
-/

namespace OrDegree

open MvPolynomial

variable {ι : Type} {F Ω : Type*} [Field F] {ε : ℝ} {f : (ι → Bool) → Bool} {d : ℕ}

@[simp] theorem bit_true : (bit true : F) = 1 := rfl

@[simp] theorem bit_false : (bit false : F) = 0 := rfl

theorem bit_and (a b : Bool) : (bit (a && b) : F) = bit a * bit b := by cases a <;> simp

theorem bit_injective : Function.Injective (bit : Bool → F) := fun a b => by cases a <;> cases b <;> simp

theorem degree_bit (i : ι) : HasCubeDegreeLE (fun x : ι → Bool => (bit (x i) : F)) 1 := hasCubeDegreeLE_bit i

/-- A random function of degree `d` that is rarely wrong bounds the probabilistic degree. -/
theorem pdeg_le (ν : Law Ω) (P : Ω → (ι → Bool) → F) (degree : ∀ ω ∈ ν.support, HasCubeDegreeLE (P ω) d)
    (error : ∀ x, (ν.pr fun ω => P ω x ≠ bit (f x)) ≤ ε) : pdeg F ε f ≤ d := by
  choose! poly low value using degree
  refine Nat.sInf_le ⟨ν.map poly, by simpa [Law.mem_support_map] using low, fun x => ?_⟩
  rw [Law.pr_map, ν.pr_congr_support (F := fun ω => P ω x = bit (f x)) fun ω hω => by rw [value ω hω]]
  linarith [ν.pr_not fun ω => P ω x = bit (f x), error x]

theorem pdeg_le_of_exact (hε : 0 ≤ ε) (h : HasCubeDegreeLE (fun x => (bit (f x) : F)) d) : pdeg F ε f ≤ d :=
  pdeg_le (.pure ()) _ (fun _ _ => h) (by simpa using hε)

variable (F) [Fintype ι]

/-- The probabilistic degree is a true minimum: there is a probabilistic polynomial of that degree. -/
theorem pdeg_attained (hε : 0 ≤ ε) (f : (ι → Bool) → Bool) :
    ∃ p : Law (MvPolynomial ι F), IsProbabilisticPolynomial p ε f (pdeg F ε f) := by
  obtain ⟨P, degree, value⟩ := hasCubeDegreeLE_card fun x => (bit (f x) : F)
  exact Nat.sInf_mem (s := {d | ∃ p : Law (MvPolynomial ι F), IsProbabilisticPolynomial p ε f d})
    ⟨_, .pure P, by simpa using degree, fun x => by simpa [Law.pr, ← value] using hε⟩

/-- A probabilistic polynomial of the least degree, as a random function on the cube. -/
theorem exists_optimal (hε : 0 ≤ ε) (f : (ι → Bool) → Bool) : ∃ p : Law ((ι → Bool) → F),
    (∀ P ∈ p.support, HasCubeDegreeLE P (pdeg F ε f)) ∧ ∀ x, (p.pr fun P => P x ≠ bit (f x)) ≤ ε := by
  obtain ⟨p, hp⟩ := pdeg_attained F hε f
  refine ⟨p.map fun P x => eval (cubePoint x) P, fun _ h => ?_, fun x => ?_⟩
  · obtain ⟨P, hP, rfl⟩ := Law.mem_support_map.1 h
    exact .of_eval (hp.degree_le P hP)
  · rw [Law.pr_map, Law.pr_not]
    linarith [hp.correct x]

variable {F} in
theorem pdeg_anti {ε' : ℝ} (hε : 0 ≤ ε) (h : ε ≤ ε') : pdeg F ε' f ≤ pdeg F ε f :=
  have ⟨p, degree, error⟩ := exists_optimal F hε f
  pdeg_le p id degree fun x => (error x).trans h

end OrDegree
