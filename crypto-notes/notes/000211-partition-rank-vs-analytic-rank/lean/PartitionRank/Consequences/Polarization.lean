import PartitionRank.Multilinear.Tensors
import Shared.Algebra.MvPolynomial.Derivative
import Shared.Algebra.MvPolynomial.Differences

/-!
# The multilinear form of a polynomial

A polynomial `P` of degree `k` becomes a `k`-linear form when it is differenced `k` times. Setting all the arguments of
that form equal gives back `k!` times the top-degree part of `P`.
-/

noncomputable section

namespace PartitionRank

open Finset MvPolynomial

variable {K σ : Type} [Field K]

theorem totalDegree_induction {motive : ℕ → MvPolynomial σ K → Prop} (const : ∀ m c, motive m (C c))
    (add : ∀ m P Q, motive m P → motive m Q → motive m (P + Q))
    (mul_X : ∀ m P a, P.totalDegree ≤ m → motive m P → motive (m + 1) (P * X a))
    {m : ℕ} {P : MvPolynomial σ K} (degree : P.totalDegree ≤ m) : motive m P := by
  have term (m : ℕ) (s : σ →₀ ℕ) (c : K) (hs : (s.sum fun _ e => e) ≤ m) : motive m (monomial s c) := by
    induction m using Nat.strong_induction_on generalizing s with | _ m ih =>
    obtain rfl | ne := eq_or_ne s 0
    · exact const m c
    obtain ⟨a, ha⟩ := Finsupp.ne_iff.1 ne
    obtain ⟨t, rfl⟩ := le_iff_exists_add'.1 (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero ha) : Finsupp.single a 1 ≤ s)
    rw [Finsupp.sum_id_add, Finsupp.sum_single_index rfl] at hs
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < m by omega)
    rw [monomial_add_single, pow_one]
    exact mul_X m _ a ((totalDegree_monomial_le t c).trans (Nat.le_of_succ_le_succ hs)) (ih m (by omega) t (by omega))
  rw [P.as_sum]
  exact sum_induction _ _ (add m) (by simpa using const m 0) fun s hs => term m s _ (totalDegree_le_iff.1 degree s hs)

variable [Fintype σ] [DecidableEq σ]

/-- What is left of the difference `P(x + y) - P(x)` after its part that is linear in `y`. -/
def remainder (P : MvPolynomial σ K) (y x : σ → K) : K :=
  eval (x + y) P - eval x P - ∑ a, y a * eval x (pderiv a P)

/-- In `x`, the remainder has degree two less than `P`. -/
theorem hasDegreeLE_remainder {m : ℕ} {P : MvPolynomial σ K} (degree : P.totalDegree ≤ m) (y : σ → K) :
    HasDegreeLE (remainder P y) (m - 2) ∧ (m ≤ 1 → remainder P y = 0) := by
  have of_zero {m} {P : MvPolynomial σ K} (h : remainder P y = 0) :
      HasDegreeLE (remainder P y) (m - 2) ∧ (m ≤ 1 → remainder P y = 0) := ⟨h ▸ .const 0, fun _ => h⟩
  refine totalDegree_induction (motive := fun m P => HasDegreeLE (remainder P y) (m - 2) ∧ (m ≤ 1 → remainder P y = 0))
    (fun m c => of_zero (by ext; simp [remainder])) (fun m P Q hP hQ => ?_) (fun m P b degree ih => ?_) degree
  · rw [show remainder (P + Q) y = remainder P y + remainder Q y by
      ext; simp only [remainder, map_add, mul_add, sum_add_distrib, Pi.add_apply]; ring]
    exact ⟨hP.1.add hQ.1, fun h => by rw [hP.2 h, hQ.2 h, add_zero]⟩
  have rule (x) : remainder P y x * (x b + y b) + y b * ∑ a, y a * eval x (pderiv a P) = remainder (P * X b) y x := by
    simp only [remainder, pderiv_mul, pderiv_X_eq_ite]
    simp [apply_ite (eval x), mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul]
    ring
  have slope : HasDegreeLE (fun x => y b * ∑ a, y a * eval x (pderiv a P)) (m - 1) :=
    .const_mul _ (.sum fun a _ => .const_mul _ (.of_eval ((totalDegree_pderiv_le a P).trans (by omega))))
  match m with
  | 0 =>
    refine of_zero (_root_.funext fun x => ?_)
    rw [← rule, ih.2 zero_le_one, totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 degree)]
    simp
  | 1 => exact ⟨slope.congr fun x => by simp [← rule, ih.2], by omega⟩
  | m + 2 => exact ⟨((ih.1.mul ((hasDegreeLE_apply b).add (.const (y b)))).add slope).congr rule, by omega⟩

/-- The `k`-th derivative of `P` at the origin, in the directions `y`. -/
def polarization : ∀ k : ℕ, MvPolynomial σ K → MultilinearMap K (fun _ : Fin k => σ → K) K
  | 0, P => .constOfIsEmpty K _ (P.coeff 0)
  | k + 1, P => LinearMap.uncurryLeft (Fintype.linearCombination K fun a => polarization k (pderiv a P))

omit [DecidableEq σ] in
theorem polarization_succ (k : ℕ) (P : MvPolynomial σ K) (y : Fin (k + 1) → σ → K) :
    polarization (k + 1) P y = ∑ a, y 0 a * polarization k (pderiv a P) fun i => y i.succ := by
  simp [polarization, Fintype.linearCombination_apply, Fin.tail_def]

omit [DecidableEq σ] in
/-- Euler's identity, `k` times. -/
theorem polarization_diagonal (k : ℕ) (P : MvPolynomial σ K) (x : σ → K) :
    (polarization k P fun _ => x) = k.factorial * eval x (homogeneousComponent k P) := by
  induction k generalizing P with
  | zero => simp [polarization, homogeneousComponent_zero]
  | succ k ih =>
    have commute (a) : homogeneousComponent k (pderiv a P) = pderiv a (homogeneousComponent (k + 1) P) :=
      MvPolynomial.ext _ _ fun s => by simp [coeff_homogeneousComponent, coeff_pderiv, Finsupp.sum_id_add]
    have euler := congrArg (eval x) (homogeneousComponent_isHomogeneous (k + 1) P).sum_X_mul_pderiv
    simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at euler
    simp only [polarization_succ, ih, commute, mul_left_comm (x _), ← mul_sum, euler, Nat.factorial_succ, Nat.cast_mul]
    ring

/-- Differencing `k` times is differentiating `k` times, since the remainders are of too low a degree to survive. -/
theorem iteratedDifference_eq_polarization {k : ℕ} {P : MvPolynomial σ K} (degree : P.totalDegree ≤ k)
    (y : Fin k → σ → K) (x : σ → K) : iteratedDifference (List.ofFn y) (eval · P) x = polarization k P y := by
  have linear (l : List (σ → K)) (c : σ → K) (f e : (σ → K) → K) (g : σ → (σ → K) → K)
      (h : ∀ x, f x = e x + ∑ a, c a * g a x) :
      iteratedDifference l f x = iteratedDifference l e x + ∑ a, c a * iteratedDifference l (g a) x := by
    induction l generalizing f e g with
    | nil => exact h x
    | cons v l ih => exact ih _ _ _ fun x => by simp only [h, mul_sub, sum_sub_distrib]; ring
  induction k generalizing P with
  | zero =>
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 degree)]
    simp [iteratedDifference, polarization]
  | succ k ih =>
    have killed : iteratedDifference (List.ofFn fun i : Fin k => y i.succ) (remainder P (y 0)) = 0 := by
      obtain _ | k := k
      · simpa [iteratedDifference] using (hasDegreeLE_remainder degree (y 0)).2 le_rfl
      · exact (hasDegreeLE_remainder degree (y 0)).1.iteratedDifference_eq_zero (by simp)
    rw [List.ofFn_succ, iteratedDifference, linear _ (y 0) _ (remainder P (y 0)) (fun a => (eval · (pderiv a P)))
      (by simp [remainder]), killed, Pi.zero_apply, zero_add, polarization_succ]
    exact sum_congr rfl fun a _ => congrArg _ (ih ((totalDegree_pderiv_le a P).trans (by omega)) _)

/-- With all its arguments equal, a multilinear form is a homogeneous polynomial. -/
theorem exists_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] (T : MultilinearMap K (fun _ : ι => σ → K) K) :
    ∃ A : MvPolynomial σ K, A.IsHomogeneous (Fintype.card ι) ∧ ∀ x, (T fun _ => x) = eval x A := by
  refine ⟨∑ j : ι → σ, C (T fun i => Pi.single (j i) 1) * ∏ i, X (j i), .sum _ _ _ fun j _ => .C_mul ?_ _, fun x => ?_⟩
  · simpa using IsHomogeneous.prod univ _ _ fun i _ => isHomogeneous_X K (j i)
  · simp [apply_eq_sum_single T fun _ => x, mul_comm]

end PartitionRank
