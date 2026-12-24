import AaronsonAmbainis.Basics.Degree
import AaronsonAmbainis.Certificates.Sensitivity

/-!
# Changes that overlap

These are Steps 2 and 3 of the proof of Lemma 4.2. There is a switch for each change in a list. A coordinate has to respond
fully when one of the changes that touch it is switched on, and must not overshoot when all of them are. A Chebyshev
polynomial of degree `D` does this for up to `(2 D / π)²` changes.
-/

noncomputable section
namespace AaronsonAmbainis.Certificates
open Finset Function Polynomial
open scoped Real

/-- **Step 2.** A polynomial `r(u) = u q(u)` of degree at most `D` with `r(1) = 1`, which stays in `[0, 1]` up to
`(2 D / π)²`. -/
theorem exists_response {D : ℕ} (pos : 1 ≤ D) :
    ∃ q : ℝ[X], q.natDegree < D ∧ q.eval 1 = 1 ∧ ∀ u, 0 ≤ u → u ≤ (2 * D / π) ^ 2 → u * q.eval u ∈ Set.Icc 0 1 := by
  have hD : (0 : ℝ) < D := by exact_mod_cast pos
  let c := 1 - Real.cos (π / D)
  let r : ℝ[X] := C (1 / 2) * (1 - (Chebyshev.T ℝ D).comp (1 - C c * X))
  have eval_r (u : ℝ) : r.eval u = 1 / 2 * (1 - (Chebyshev.T ℝ D).eval (1 - c * u)) := by simp [r]
  have degree_r : r.natDegree ≤ D := by
    have linear : (1 - C c * X : ℝ[X]).natDegree ≤ 1 := by compute_degree
    refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_comp_le.trans ?_)))
    exact (Nat.mul_le_mul (Chebyshev.natDegree_T_le ℝ D) linear).trans_eq (mul_one D)
  obtain ⟨q, hq⟩ : X ∣ r := X_dvd_iff.2 (by simp [coeff_zero_eq_eval_zero, eval_r])
  have eval_q (u : ℝ) : u * q.eval u = r.eval u := by rw [hq, eval_mul, eval_X]
  have one : q.eval 1 = 1 := by
    rw [← one_mul (q.eval 1), eval_q, eval_r, mul_one, sub_sub_cancel, Chebyshev.T_real_cos, Int.cast_natCast,
      mul_div_cancel₀ _ hD.ne', Real.cos_pi]
    norm_num
  refine ⟨q, ?_, one, fun u nonneg le => ?_⟩
  · rwa [hq, natDegree_X_mul (by rintro rfl; simp at one)] at degree_r
  · have c_nonneg : 0 ≤ c := sub_nonneg.2 (Real.cos_le_one _)
    have c_le : c ≤ (π / D) ^ 2 / 2 := sub_le_comm.1 Real.one_sub_sq_div_two_le_cos
    have le_two : c * u ≤ 2 := (mul_le_mul c_le le nonneg (by positivity)).trans_eq (by field_simp)
    have inside : |1 - c * u| ≤ 1 := abs_le.2 ⟨by linarith, by linarith [mul_nonneg c_nonneg nonneg]⟩
    obtain ⟨lower, upper⟩ := abs_le.1 (Chebyshev.abs_eval_T_real_le_one D inside)
    rw [eval_q, eval_r]
    constructor <;> linarith

variable {J α : Type} {Ω : ProductSpace} {d D : ℕ}

/-- A function of degree `d`, applied to independent coordinates whose distributions have degree `D` in the switches,
has a mean of degree `d D`. -/
theorem degree_of_mean {f : Ω → ℝ} (degree : DegreeAtMost d f) (ν : ∀ i, (J → Bool) → Law (Ω.Value i))
    (hν : ∀ i φ, HasCubeDegreeLE (fun y => (ν i y).ex φ) D) :
    HasCubeDegreeLE (fun y => (Law.pi fun i => ν i y).ex f) (d * D) := by
  induction degree with
  | add _ _ ih ih' => simpa only [Law.ex_add] using ih.add ih'
  | @reads f S small depends =>
    refine HasDegreeLEIn.mono ?_ (Nat.mul_le_mul_right D small)
    replace depends : DependsOn f S := depends
    clear small
    induction S using Finset.induction_on generalizing f with
    | empty =>
      obtain ⟨x⟩ := Ω.law.nonempty
      refine (HasDegreeLEIn.const (f x)).congr fun y => ?_
      rw [Law.ex_congr _ fun z => depends (y := x) (by simp), Law.ex_const]
    | insert i S hi ih =>
      rw [card_insert_of_notMem hi, Nat.succ_mul, add_comm]
      have fixed (v) : DependsOn (fun x => f (update x i v)) S := erase_insert hi ▸ depends.update i v
      refine (HasDegreeLEIn.sum (I := univ) fun v _ => HasDegreeLEIn.mul
        (show HasCubeDegreeLE (fun y => (ν i y).mass v) D from hν i _) (ih (fixed v))).congr fun y => ?_
      rw [Law.ex_pi_update _ i f, Law.ex_comm, Law.ex_eq_sum_mass (ν i y)]

variable [Fintype J]

/-- The value `w j` with probability `p j`, and the value `v` with the probability that remains. -/
def deviate (v : α) (w : J → α) (p : J → ℝ) (nonneg : ∀ j, 0 ≤ p j) (sum_le : ∑ j, p j ≤ 1) : Law α where
  ex φ := φ v + ∑ j, p j * (φ (w j) - φ v)
  isAverage := by
    refine ⟨Option J, inferInstance, (·.elim (1 - ∑ j, p j) p), (·.elim v w), ?_, by simp, fun φ => ?_⟩
    · rintro (_ | j)
      exacts [sub_nonneg.2 sum_le, nonneg j]
    · simp only [Fintype.sum_option, Option.elim, mul_sub, sum_sub_distrib, ← sum_mul]
      ring

variable [DecidableEq J]

/-- **Step 3, for one coordinate.** Its value is `v`, and change `j` wants it to be `w j`. If at most `(2 D / π)²` changes
touch it, then it can obey each single switch, with a distribution of degree `D` in the switches. -/
theorem exists_switched_value (pos : 1 ≤ D) (v : α) (w : J → α) [∀ j, Decidable (v = w j)]
    (few : (∑ j, if v = w j then 0 else 1) ≤ (2 * D / π) ^ 2) :
    ∃ ν : (J → Bool) → Law α, ν allOff = .pure v ∧ (∀ j, ν (onlyOn j) = .pure (w j)) ∧
      ∀ φ, HasCubeDegreeLE (fun y => (ν y).ex φ) D := by
  obtain ⟨q, degree_q, q_one, bounded⟩ := exists_response pos
  -- `pull y j` is `1` if change `j` is on and touches the coordinate, and `u y` counts these changes.
  let pull (y : J → Bool) (j : J) : ℝ := (if v = w j then 0 else 1) * cubePoint y j
  let u (y : J → Bool) : ℝ := ∑ j, pull y j
  have pull_mem (y j) : 0 ≤ pull y j ∧ pull y j ≤ if v = w j then 0 else 1 := by
    simp only [pull, cubePoint]
    split_ifs <;> simp
  have response (y) : u y * q.eval (u y) ∈ Set.Icc 0 1 :=
    bounded _ (sum_nonneg fun j _ => (pull_mem y j).1) ((sum_le_sum fun j _ => (pull_mem y j).2).trans few)
  have nonneg (y j) : 0 ≤ pull y j * q.eval (u y) := by
    obtain zero | positive := (pull_mem y j).1.eq_or_lt
    · rw [← zero, zero_mul]
    · have u_pos : 0 < u y := positive.trans_le (single_le_sum (fun j _ => (pull_mem y j).1) (mem_univ j))
      exact mul_nonneg positive.le (nonneg_of_mul_nonneg_right (response y).1 u_pos)
  refine ⟨fun y => deviate v w _ (nonneg y) (by rw [← sum_mul]; exact (response y).2), ?_, fun j => ?_, fun φ => ?_⟩
  · exact Law.ext' fun φ => by simp [deviate, pull, cubePoint, allOff]
  · have single (k) : pull (onlyOn j) k = if k = j then if v = w j then 0 else 1 else 0 := by
      obtain rfl | h := eq_or_ne k j <;> simp [pull, cubePoint, onlyOn, *]
    refine Law.ext' fun φ => ?_
    simp only [deviate, u, single]
    by_cases h : v = w j <;> simp [h, q_one]
  · have degree_pull (j) : HasCubeDegreeLE (pull · j) 1 := (HasDegreeLEIn.coord j).const_mul _
    have degree_u : HasCubeDegreeLE u 1 := .sum fun j _ => degree_pull j
    have degree_response : HasCubeDegreeLE (fun y => q.eval (u y)) (D - 1) := by
      simp only [eval_eq_sum_range' degree_q]
      exact .sum fun k hk => ((degree_u.pow k).const_mul _).mono (by have := mem_range.1 hk; omega)
    exact (HasDegreeLEIn.const _).add (.sum fun j _ => (((degree_pull j).mul degree_response).mul_const _).mono (by omega))

/-- **Steps 2 to 4 together.** If a list of changes to `x` touches no coordinate more than `(2 D / π)²` times, then its
gains add up to at most `(d D)²`. -/
theorem sum_overlapping_gains_le {f : Ω → ℝ} (degree : DegreeAtMost d f) (bounded : ∀ x, f x ∈ Set.Icc 0 1) (pos : 1 ≤ D)
    (x : Ω) (z : J → Ω) (few : ∀ i, (∑ j, if x i = z j i then 0 else 1) ≤ (2 * D / π) ^ 2) :
    ∑ j, (f (z j) - f x) ≤ (d * D) ^ 2 := by
  choose ν when_off when_on degree_ν using fun i => exists_switched_value pos (x i) (z · i) (few i)
  simpa only [when_off, when_on, Law.pi_pure, Law.ex_pure, Nat.cast_mul] using
    sum_gains_le (degree_of_mean degree ν degree_ν) fun y =>
      ⟨Law.const_le_ex _ fun z => (bounded z).1, Law.ex_le_const _ fun z => (bounded z).2⟩

end AaronsonAmbainis.Certificates
