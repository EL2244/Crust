import DeterminantPCP.Tests.Interpolation
import Shared.Algebra.MvPolynomial.SchwartzZippel

/-!
# Checks on the definitions

The proof uses none of these. They show that the hypotheses of the statements can be met, and that the definitions are real
conditions: constraints and the low-degree test can fail, the ordinary product has high degree when all variables move, and
the axes do not evade.
-/

noncomputable section

namespace DeterminantPCP.Sanity

open Complexity Polynomial

/-- The circuit with one input `x` and one gate, which computes `op x x`. -/
def oneGate (op : F2 → F2 → F2) : BooleanCircuit :=
  ⟨1, 1, {op := fun _ => op, left := fun _ => .inl 0, right := fun _ => .inl 0, out := fun _ => .inr (.inr 0)}⟩

theorem run_oneGate (op : F2 → F2 → F2) (x : Fin 1 → F2) : (oneGate op).2.run x () = op (x 0) (x 0) :=
  (Gates.value.eq_def _ _ _).trans rfl

/-- Both cases of the theorems occur: `x AND x` is satisfiable, and `x XOR x` is not. -/
theorem both_cases_occur : oneGate (· * ·) ∈ CircuitSAT ∧ oneGate (· + ·) ∉ CircuitSAT :=
  ⟨⟨fun _ => 1, (run_oneGate _ _).trans (mul_one 1)⟩,
    fun ⟨x, accepts⟩ => (by decide : ∀ a : F2, a + a ≠ 1) _ ((run_oneGate _ x).symm.trans accepts)⟩

variable {F : Type} [Field F] [Fintype F] {d s : ℕ}

/-- In a field that is large enough, `offsets` is the uniform law on the tuples of distinct nonzero elements. -/
theorem offsets_uniform (large : d + 2 ≤ Fintype.card F) :
    ∃ _ : Nonempty {t : Fin (d + 1) → F // Function.Injective t ∧ ∀ i, t i ≠ 0},
      offsets F d = law fun t : {t : Fin (d + 1) → F // Function.Injective t ∧ ∀ i, t i ≠ 0} => t.val :=
  have some := nonempty_subtype.2 (exists_offsets large)
  ⟨some, unif_cond_eq_law _⟩

/-- The low-degree test never rejects a function that has low degree along all its directions. -/
theorem test_accepts_low_degree {X Y : Type} [AddCommGroup X] [Module F X] [Finite X] [AddCommGroup Y] [Module F Y]
    (large : d + 2 ≤ Fintype.card F) {H : Law X} {f : X → Y} (low : ∀ h ∈ H.support, DegreeAlong F f d h) :
    rejection F H d f = 0 :=
  rejection_eq_zero large low

/-- It always rejects the function `x ^ (d + 1)` on a line, whose degree is too high by one. -/
theorem test_rejects_high_degree (large : d + 2 ≤ Fintype.card F) :
    rejection F (Law.pure (1 : F)) d (fun x : F => x ^ (d + 1)) = 1 := by
  classical
  refine Law.pr_eq_one_iff.2 fun ((h, t), x) possible accepts => ?_
  obtain ⟨hh, ht⟩ := Law.mem_support_prod.1 (Law.mem_support_prod.1 possible).1
  obtain rfl : h = 1 := by simpa using hh
  obtain ⟨distinct, nonzero⟩ := (mem_support_offsets large).1 ht
  -- The interpolant of `(x + T) ^ (d + 1)` differs from it by the polynomial that vanishes at the offsets.
  have monic : ((X + C x) ^ (d + 1) : F[X]).Monic := (monic_X_add_C x).pow _
  have degree : ((X + C x) ^ (d + 1) : F[X]).degree = (Finset.univ : Finset (Fin (d + 1))).card := by
    simp [degree_X_add_C]
  have value := Lagrange.eval_eq_sum (s := Finset.univ) (f := (X + C x) ^ (d + 1) - Lagrange.nodal Finset.univ t)
    distinct.injOn (degree ▸ degree_sub_lt (by rw [degree, Lagrange.degree_nodal]) monic.ne_zero
      (by rw [monic, Lagrange.nodal_monic])) 0
  simp only [eval_sub, eval_pow, eval_add, eval_X, eval_C, Lagrange.eval_nodal_at_node (Finset.mem_univ _), sub_zero,
    zero_add] at value
  simp only [predict, Lagrange.eval_basis, smul_eq_mul, mul_one, mul_comm _ (_ ^ (d + 1)), add_comm x] at accepts
  refine Lagrange.eval_nodal_not_at_node (s := Finset.univ) (v := t) (x := 0) (fun i _ => (nonzero i).symm) ?_
  exact sub_eq_self.1 (value.trans accepts.symm)

/-- The numerical hypotheses of `LowDegreeTest` hold for `d = 9`, `r = 2⁻²⁰` and a field of `4 ^ 23` elements, and the
directions of `SmallSpace` are then evading enough. -/
theorem test_parameters :
    let r : ℝ := 1 / 2 ^ 20
    1 / (4 ^ 23 - 1) ≤ r ∧ r ≤ 1 / (2 ^ 9 * (9 + 2) ^ 3) ∧ 5 / 2 ^ 23 ≤ r := by
  norm_num

/-- Along a direction that moves all `s` variables, their product has full degree. -/
theorem product_has_high_degree (large : s < Fintype.card F) {h : Fin s → F} (moves : ∀ i, h i ≠ 0)
    (low : DegreeAlong F (fun x : Fin s → F => ∏ i, x i) d h) : s ≤ d := by
  by_contra! small
  obtain ⟨y, hy⟩ := low.const_mul (∏ i, h i)⁻¹ 0
  have power (t : F) : (∏ i, h i)⁻¹ * ∏ i, (0 + t • h) i = t ^ s := by
    rw [inv_mul_eq_iff_eq_mul₀ (Finset.prod_ne_zero_iff.2 fun i _ => moves i), mul_comm]
    simp [Finset.prod_mul_distrib]
  simp only [power] at hy
  let p : F[X] := ∑ i : Fin (d + 1), C (y i) * X ^ i.val
  have degree : p.natDegree ≤ d :=
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.2)
  have same : X ^ s - p = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
    (fun t => by simpa [p, eval_finsetSum, sub_eq_zero, mul_comm (y _)] using hy t)
    ((natDegree_sub_le _ _).trans_lt (by rw [natDegree_X_pow]; omega))
  rw [← sub_eq_zero.1 same, natDegree_X_pow] at degree
  omega

/-- The axes, along which a product has degree one, do not evade: nearly all of them lie in the hyperplane `x₀ = 0`. -/
theorem axes_do_not_evade {η : ℝ}
    (evading : Evading F (law fun p : Fin (s + 1) × F => (Pi.single p.1 p.2 : Fin (s + 1) → F)) η) :
    1 - 1 / (s + 1) ≤ η := by
  let first : (Fin (s + 1) → F) →ₗ[F] F := LinearMap.proj 0
  have nonzero : first ≠ 0 := fun zero => one_ne_zero (LinearMap.congr_fun zero 1)
  calc 1 - 1 / (s + 1 : ℝ) = (unif (Fin (s + 1))).pr fun i => ¬ i = 0 := by simp [Law.pr_not, pr_unif_eq]
    _ = (unif (Fin (s + 1) × F)).pr fun p => ¬ p.1 = 0 := (pr_unif_fst _).symm
    _ ≤ (unif (Fin (s + 1) × F)).pr fun p => first (Pi.single p.1 p.2) = 0 :=
      Law.pr_mono _ fun p other => by simp [first, Ne.symm other]
    _ ≤ η := evading first nonzero 0

/-- A constraint can hold and can fail. This one says that the first coordinate at the point `x` is zero. -/
theorem constraint_can_fail {X : Type} (x : X) :
    ∃ c : QuadraticConstraint F X, ∀ f, c.Holds f ↔ f x 0 = 0 := by
  refine ⟨⟨fun _ => x, fun i => if i = 0 then ⟨fun z => z 0, (HasDegreeLEIn.coord 0).mono one_le_two⟩ else
    ⟨fun _ => 0, HasDegreeLEIn.const 0⟩⟩, fun f => ?_⟩
  simp [QuadraticConstraint.Holds, Fin.sum_univ_succ, Fin.succ_ne_zero]

open Classical in
/-- A constraint cannot apply an arbitrary function to a symbol: the indicator of one symbol does not have degree 2. -/
theorem indicator_not_quadratic (large : 3 ≤ Fintype.card F) :
    ¬ HasDegreeLE (fun z : Fin 4 → F => if z = 0 then (1 : F) else 0) 2 := fun low => by
  have few := low.card_eq_mul_card_le (HasDegreeLEIn.const 0) fun zero => by simpa using congrFun zero 0
  rw [show (Finset.univ.filter fun z : Fin 4 → F => (if z = 0 then (1 : F) else 0) = 0) = Finset.univ.erase 0 by ext; simp,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at few
  have many : 3 ^ 4 ≤ Fintype.card F ^ 4 := Nat.pow_le_pow_left large 4
  have := (Nat.mul_le_mul_left _ large).trans few
  omega

end DeterminantPCP.Sanity
