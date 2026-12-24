import DualDistance.Interpolation.Zeros
import Shared.Algebra.Codes.ReedSolomon

/-!
# Sums over the curve

There are `r` points over each value of `t`. Summing over them kills the monomials `tⁱ wʲ` with `j < r - 1` and sends
`tⁱ w ^ (r - 1)` to `tⁱ`. So it turns a function of low weight into a polynomial in `t` of low degree. Parts (b) and (c)
of Lemma 4.1 both follow, and (c) needs no bound on the weight.
-/

noncomputable section
namespace DualDistance.Curve
open Filtration Finset Polynomial SquareField
variable {F : Type} {r : ℕ} [Field F] [Fintype F]

open Classical in
/-- The solutions of `w ^ r + w = s`. -/
def solutions (r : ℕ) (s : F) : Finset F := {w | w ^ r + w = s}

@[simp] theorem mem_solutions {s w : F} : w ∈ solutions r s ↔ w ^ r + w = s := by simp [solutions]

open Classical in
/-- The sum of a function over the points above each `t`. -/
def trace : (Curve F r → F) →ₗ[F] F → F where
  toFun f t := ∑ p with p.t = t, f p
  map_add' _ _ := funext fun _ => sum_add_distrib
  map_smul' _ _ := funext fun _ => (mul_sum ..).symm

open Classical in
theorem sum_above {M : Type} [AddCommMonoid M] (f : F → F → M) (t : F) :
    ∑ p : Curve F r with p.t = t, f p.t p.w = ∑ w ∈ solutions r (t ^ (r + 1)), f t w := by
  refine sum_bij' (fun p _ => p.w) (fun w hw => ⟨t, w, mem_solutions.1 hw⟩) ?_ (by simp) ?_ (by simp) ?_ <;>
    intro p hp <;> obtain rfl := (mem_filter.1 hp).2
  exacts [mem_solutions.2 p.onCurve, rfl, rfl]

variable [SquareField F r]

theorem monic_equation (s : F) : (X ^ r + (X - C s)).Monic ∧ (X ^ r + (X - C s)).natDegree = r := by
  have lt : (X - C s : F[X]).degree < (r : WithBot ℕ) := by rw [degree_X_sub_C]; exact_mod_cast two_le F
  exact ⟨monic_X_pow_add lt, by rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]⟩

/-- The map `w ↦ w ^ r + w` has at most `r` values and takes each at most `r` times, so both bounds are attained. -/
theorem card_solutions (t : F) : #(solutions r (t ^ (r + 1))) = r := by
  classical
  have le (s : F) : #(solutions r s) ≤ r :=
    (card_le_card fun w hw => by simpa [← add_sub_assoc, sub_eq_zero] using hw).trans
      ((card_filter_eval_eq_zero_le (monic_equation s).1.ne_zero univ).trans (monic_equation s).2.le)
  have norm : t ^ (r + 1) ∈ solutions r 0 := by
    rw [mem_solutions, pow_succ, mul_pow, pow_pow, mul_comm, CharTwo.add_self_eq_zero]
  refine (le _).eq_of_not_lt fun lt => lt_irrefl (r ^ 2) ?_
  calc r ^ 2 = ∑ s ∈ solutions r (0 : F), #(solutions r s) := by
        rw [← SquareField.card_eq (F := F)]
        exact card_eq_sum_card_fiberwise (s := univ) (f := fun w : F => w ^ r + w) fun w _ =>
          mem_solutions.2 (by rw [SquareField.add_pow F, pow_pow, add_comm w, CharTwo.add_self_eq_zero])
    _ < ∑ _s ∈ solutions r (0 : F), r := sum_lt_sum (fun s _ => le s) ⟨_, norm, lt⟩
    _ ≤ r ^ 2 := by rw [sum_const, sq]; exact Nat.mul_le_mul_right r (le 0)

/-- The curve has `r³` points. -/
theorem card : Fintype.card (Curve F r) = r ^ 3 := by
  classical
  rw [← card_univ, card_eq_sum_ones, ← sum_fiberwise univ Curve.t]
  simp only [sum_above fun _ _ => 1]
  simp [card_solutions, SquareField.card_eq, ← pow_succ]

instance : Nontrivial (Curve F r) :=
  Fintype.one_lt_card_iff_nontrivial.1 (card (F := F) ▸ Nat.one_lt_pow (by omega) (two_le F))

/-- Lagrange interpolation gives the power sums of the solutions, because the equation has derivative 1. -/
theorem sum_solutions_pow (t : F) {j : ℕ} (hj : j < r) :
    ∑ w ∈ solutions r (t ^ (r + 1)), w ^ j = if r - 1 = j then 1 else 0 := by
  classical
  have factors : X ^ r + (X - C (t ^ (r + 1))) = Lagrange.nodal (solutions r (t ^ (r + 1))) id := by
    refine eq_of_monic_of_dvd_of_natDegree_le Lagrange.nodal_monic (monic_equation _).1
      (prod_X_sub_C_dvd_of_eval_eq_zero fun w hw => ?_) ?_
    · simpa [← add_sub_assoc, sub_eq_zero] using hw
    · rw [(monic_equation _).2, Lagrange.natDegree_nodal, card_solutions]
  have slope (w) (hw : w ∈ solutions r (t ^ (r + 1))) : ∏ v ∈ (solutions r (t ^ (r + 1))).erase w, (w - v) = 1 := by
    simpa [← factors, Lagrange.eval_nodal, cast_eq_zero F, derivative_X_pow, -map_pow] using
      (Lagrange.eval_nodal_derivative_eval_node_eq (v := id) hw).symm
  have := Lagrange.coeff_eq_sum (v := id) (s := solutions r (t ^ (r + 1))) (P := X ^ j) (Set.injOn_id _)
    (by rw [degree_X_pow, card_solutions]; exact_mod_cast hj)
  rw [card_solutions, coeff_X_pow] at this
  exact (this.trans (sum_congr rfl fun w hw => by simp [slope w hw])).symm

/-- The trace of a function of low weight is a polynomial of degree less than `k`. -/
theorem trace_mem {f : Curve F r → F} {k : ℕ} (hf : f ∈ weight F r (r * k + r ^ 2 - 2)) :
    trace f ∈ LinearCode.reedSolomon id k := by
  refine Submodule.mem_comap.1 (onCurve_t_w.weightIn_le (two_le F) (fun i j hj light => ?_) hf)
  have : trace (Curve.t ^ i * Curve.w ^ j : Curve F r → F) = fun t => t ^ i * if r - 1 = j then 1 else 0 :=
    funext fun t => by rw [← sum_solutions_pow t hj, mul_sum]; exact sum_above (r := r) (fun t w => t ^ i * w ^ j) t
  rw [Submodule.mem_comap, this]
  split_ifs with top
  · obtain rfl : r = j + 1 := by omega
    have : (i : ℤ) < k := lt_of_mul_lt_mul_left (a := (j + 1 : ℤ)) (by push_cast at light; linarith) (by positivity)
    exact Submodule.subset_span ⟨⟨i, by exact_mod_cast this⟩, by simp; rfl⟩
  · simp only [mul_zero]
    exact Submodule.zero_mem _

/-- **Lemma 4.1(b).** A function of weight at most `r³` sums to zero. -/
theorem sum_eq_zero {f : Curve F r → F} (hf : f ∈ weight F r (r ^ 3)) : ∑ p, f p = 0 := by
  classical
  have hr : (2 : ℤ) ≤ r := by exact_mod_cast two_le F
  have low : trace f ∈ LinearCode.reedSolomon id (Fintype.card F - 1) := trace_mem <| mono _ hf <| by
    rw [Nat.cast_sub Fintype.card_pos, SquareField.card_eq]
    push_cast
    nlinarith
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 low
  calc ∑ p, f p = ∑ t, trace f t := (sum_fiberwise univ Curve.t f).symm
    _ = ∑ i, c i * ∑ t : F, t ^ (i : ℕ) := by simp only [← hc, Finset.sum_apply, mul_sum]; exact sum_comm
    _ = 0 := Finset.sum_eq_zero fun i _ => by rw [FiniteField.sum_pow_lt_card_sub_one F i i.2, mul_zero]

/-- **Lemma 4.1(c).** A function of weight at most `c` that depends only on `t` is a polynomial in `t` of degree at most
`c / r`. -/
theorem exists_polynomial {f : F → F} {c : ℕ} (hf : (fun p => f p.t) ∈ weight F r c) :
    ∃ P : Polynomial F, P.natDegree ≤ c / r ∧ ∀ t, f t = P.eval t := by
  have hr := two_le F
  have eq : trace ((fun p => f p.t) * Curve.w ^ (r - 1) : Curve F r → F) = f := funext fun t =>
    (sum_above (fun t w => f t * w ^ (r - 1)) t).trans (by rw [← mul_sum, sum_solutions_pow t (by omega)]; simp)
  have light : c < r * (c / r + 1) := Nat.lt_mul_div_succ c (by omega)
  generalize c / r = d at light ⊢
  have low := trace_mem (k := d + 1) <| mul_mem_of_le _ hf (Filtration.pow_mem _ right_mem_ofPair (r - 1)) <| by
    rw [Nat.cast_sub (by omega)]
    zify at light
    push_cast
    linarith
  obtain ⟨P, degree, values⟩ := LinearCode.mem_reedSolomon.1 (eq ▸ low)
  exact ⟨P, natDegree_le_iff_coeff_eq_zero.2 ((degree_lt_iff_coeff_zero _ _).1 degree), fun t => by simp [values]⟩

end DualDistance.Curve
