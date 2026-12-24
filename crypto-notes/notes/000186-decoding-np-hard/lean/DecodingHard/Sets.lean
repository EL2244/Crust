import DecodingHard.Definitions
import Shared.Algebra.MvPolynomial.Cube
import Shared.Complexity.Math.F2
import Shared.LinearAlgebra.Subspaces

/-!
# A wrong assignment needs a crowd

A set `T` of assignments is given by its indicator function, so `T ⬝ᵥ f` is the sum of `f` over its members. The paper calls
this `λ_T(f)`. We keep the sets, and say "in degree `j`" where the paper passes to functionals on the polynomials of degree
at most `j`. One set is another *in disguise*, in degree `j`, if all these polynomials have the same sum over both. The number
of members of `T` is `hammingNorm T`.
-/

noncomputable section

namespace DecodingHard

open Complexity Finset Matrix

variable {n d j : ℕ}

/-! ## Tests -/

/-- A test is an affine function, which is given by its constant term and its `n` other coefficients. -/
abbrev Test (n : ℕ) : Type := Fin (n + 1) → F2

/-- The value of a test. The assignment `z` passes if this is 1. -/
def test (a : Test n) (z : Word n) : F2 := a ⬝ᵥ Fin.cons 1 z

@[simp] theorem test_zero (z : Word n) : test 0 z = 0 := zero_dotProduct _
@[simp] theorem test_add (a b : Test n) (z : Word n) : test (a + b) z = test a z + test b z := add_dotProduct ..
@[simp] theorem test_smul (c : F2) (a : Test n) (z : Word n) : test (c • a) z = c * test a z := smul_dotProduct ..

/-- The test that everybody passes. -/
def Test.one : Test n := Pi.single 0 1

/-- The test that reads a variable. -/
def Test.var (i : Fin n) : Test n := Pi.single i.succ 1

@[simp] theorem test_one (z : Word n) : test .one z = 1 := by simp [test, Test.one]
@[simp] theorem test_var (i : Fin n) (z : Word n) : test (.var i) z = z i := by simp [test, Test.var]

theorem degree_cons_one (i : Fin (n + 1)) : HasDegreeLE (fun z : Word n => (Fin.cons 1 z : Word (n + 1)) i) 1 := by
  induction i using Fin.cases with
  | zero => simpa using HasDegreeLEIn.const 1
  | succ i => simpa using hasDegreeLE_apply i

theorem degree_test (a : Test n) : HasDegreeLE (test a) 1 :=
  HasDegreeLEIn.sum (I := univ) fun i _ => (degree_cons_one i).const_mul (a i)

theorem exists_test {f : Word n → F2} (hf : HasDegreeLE f 1) : ∃ a, f = test a :=
  let ⟨a, b, eq⟩ := hasDegreeLEIn_one_iff.1 hf
  ⟨Fin.cons b a, funext fun z => by simp [eq, test, dotProduct, Fin.sum_univ_succ, add_comm]⟩

theorem degree_quadratic (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F2) : HasDegreeLE (quadratic M) 2 :=
  HasDegreeLEIn.sum fun i _ => .sum fun j _ => ((degree_cons_one i).const_mul (M i j)).mul (degree_cons_one j)

/-! ## Sets of assignments -/

/-- Sets of assignments, as a vector space: the sum of two sets is their symmetric difference. The product `T * f` is the set of
members of `T` at which `f` is 1. -/
abbrev Assignments (n : ℕ) : Type := Word n → F2

/-- The set whose only member is `z`. -/
def only (z : Word n) : Assignments n := Pi.single z 1

@[simp] theorem only_dotProduct (z : Word n) (f : Word n → F2) : only z ⬝ᵥ f = f z := by simp [only]

theorem mul_dotProduct (T : Assignments n) (f g : Word n → F2) : (T * f) ⬝ᵥ g = T ⬝ᵥ (f * g) :=
  sum_congr rfl fun _ _ => mul_assoc ..

/-- The sets that are the empty set in disguise: every polynomial of degree at most `j` sums to zero over them. -/
def invisible (n j : ℕ) : Submodule F2 (Assignments n) := (lowDegree (Fin n) F2 j).perp

theorem mem_invisible {T : Assignments n} : T ∈ invisible n j ↔ ∀ f, HasDegreeLE f j → T ⬝ᵥ f = 0 :=
  Submodule.mem_perp'

/-- Some question splits a set with several members so that one side is nonempty and has at most half of them. -/
theorem exists_halving_question {T : Assignments n} (several : 1 < hammingNorm T) :
    ∃ a, HasDegreeLE a 1 ∧ T * a ≠ 0 ∧ 2 * hammingNorm (T * a) ≤ hammingNorm T := by
  obtain ⟨u, hu, v, hv, ne⟩ := one_lt_card.1 several
  obtain ⟨i, differ⟩ := Function.ne_iff.1 ne
  let like (w z : Word n) : F2 := z i + (w i + 1)
  have degree (w) : HasDegreeLE (like w) 1 := (hasDegreeLE_apply i).add (.const _)
  have nonempty {w} (hw : T w ≠ 0) : T * like w ≠ 0 := fun h =>
    (by decide : ∀ t x : F2, t ≠ 0 → t * (x + (x + 1)) ≠ 0) _ _ hw (congrFun h w)
  have split : hammingNorm (T * like u) + hammingNorm (T * like v) = hammingNorm T := by
    simp only [hammingNorm_eq_sum, ← sum_add_distrib, Pi.mul_apply, like]
    have side : ∀ t x p q : F2, p ≠ q →
        (if t * (x + (p + 1)) = 0 then 0 else 1) + (if t * (x + (q + 1)) = 0 then 0 else 1) = if t = 0 then 0 else 1 := by
      decide
    exact sum_congr rfl fun z _ => side _ _ _ _ differ
  rcases le_total (hammingNorm (T * like u)) (hammingNorm (T * like v)) with h | h
  · exact ⟨like u, degree u, nonempty (mem_filter.1 hu).2, by omega⟩
  · exact ⟨like v, degree v, nonempty (mem_filter.1 hv).2, by omega⟩

/-- **Twenty questions.** With `d` questions, fewer than `2 ^ (d + 1)` members are narrowed down to exactly one. -/
theorem twenty_questions {d : ℕ} {T : Assignments n} (nonempty : T ≠ 0) (few : hammingNorm T < 2 ^ (d + 1)) :
    ∃ g, HasDegreeLE g d ∧ hammingNorm (T * g) = 1 := by
  have pos := hammingNorm_pos_iff.2 nonempty
  by_cases alone : hammingNorm T = 1
  · exact ⟨1, .const 1, by rwa [mul_one]⟩
  match d with
  | 0 => omega
  | d + 1 =>
    obtain ⟨a, ha, left, half⟩ := exists_halving_question (T := T) (by omega)
    obtain ⟨g, hg, one⟩ := twenty_questions (d := d) left (by omega)
    exact ⟨g * a, hg.mul ha, by rwa [mul_comm g, ← mul_assoc]⟩

/-- Only a large set can be the empty set in disguise, because a polynomial that singles out one member sums to 1. -/
theorem le_card_of_invisible {T : Assignments n} (h : T ∈ invisible n d) (nonempty : T ≠ 0) :
    2 ^ (d + 1) ≤ hammingNorm T := by
  by_contra! few
  obtain ⟨g, hg, one⟩ := twenty_questions nonempty few
  have parity : T ⬝ᵥ g = hammingNorm (T * g) := by
    rw [hammingNorm_eq_sum, Nat.cast_sum]
    exact sum_congr rfl fun z _ => (by decide : ∀ x : F2, x = ((if x = 0 then 0 else 1 : ℕ) : F2)) _
  rw [one, mem_invisible.1 h g hg] at parity
  exact absurd parity (by decide)

/-! ## Plausible sets -/

variable {Q : QuadraticSystem} {T : Assignments Q.n}

/-- The sets that are *plausible* in degree `j` (the paper's `V_j`): each equation, times any polynomial of degree at most
`j - 2`, sums to zero over them. There is no condition for `j < 2`. -/
def plausible (Q : QuadraticSystem) (j : ℕ) : Submodule F2 (Assignments Q.n) where
  carrier := {T | 2 ≤ j → ∀ M ∈ Q.equations, ∀ g, HasDegreeLE g (j - 2) → T ⬝ᵥ (quadratic M * g) = 0}
  zero_mem' _ _ _ _ _ := zero_dotProduct _
  add_mem' h h' hj M hM g hg := by rw [add_dotProduct, h hj M hM g hg, h' hj M hM g hg, add_zero]
  smul_mem' c T h hj M hM g hg := by rw [smul_dotProduct, h hj M hM g hg, smul_zero]

/-- A solution is plausible all by itself. -/
theorem only_mem_plausible {z : Word Q.n} (hz : z ∈ Q.solutions) : only z ∈ plausible Q j :=
  fun _ M hM g _ => by simp [hz M hM]

/-- A disguise does not affect plausibility. -/
theorem invisible_le_plausible : invisible Q.n j ≤ plausible Q j :=
  fun _ h _ M _ _ hg => mem_invisible.1 h _ (((degree_quadratic M).mul hg).mono (by omega))

/-- The members of a plausible set that pass a test are plausible in one degree less. -/
theorem survivors_plausible (h : T ∈ plausible Q (j + 1)) (a : Test Q.n) : T * test a ∈ plausible Q j := by
  intro hj M hM g hg
  rw [mul_dotProduct, mul_left_comm]
  exact h (by omega) M hM _ (((degree_test a).mul hg).mono (by omega))

/-- **A wrong assignment needs a crowd.** A set that contains one, and is plausible in degree `j + 2`, has at least
`2 ^ (j + 1)` members. -/
theorem crowd (h : T ∈ plausible Q (j + 2)) {z : Word Q.n} (member : T z ≠ 0) (wrong : z ∉ Q.solutions) :
    2 ^ (j + 1) ≤ hammingNorm T := by
  obtain ⟨M, hM, violates⟩ : ∃ M ∈ Q.equations, quadratic M z ≠ 0 := by simpa [QuadraticSystem.solutions] using wrong
  have violators : T * quadratic M ∈ invisible Q.n j :=
    mem_invisible.2 fun g hg => (mul_dotProduct ..).trans (h (by omega) M hM g hg)
  exact (le_card_of_invisible violators fun none => mul_ne_zero member violates (congrFun none z)).trans
    (hammingNorm_comp_le_hammingNorm (fun z t => t * quadratic M z) fun _ => zero_mul _)

end DecodingHard
