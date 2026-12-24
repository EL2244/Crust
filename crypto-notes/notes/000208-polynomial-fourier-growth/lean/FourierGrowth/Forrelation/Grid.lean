import Shared.Probability.Basic
/-!
# A random point of a fine grid

A uniform point of a fine grid in [-1000, 1000], moved to the nearest point of [-1, 1], takes the place of a Gaussian.
It is symmetric, it is nearly always a sign, and it has a crude form of integration by parts.
-/
noncomputable section
namespace FourierGrowth.Forrelation
open Finset Real

/-- The grid with mesh 1/N in [-1000, 1000]. -/
abbrev Grid (N : ℕ) := Fin (2000 * N + 1)

variable {N : ℕ}

/-- The nearest point of [-1, 1]. -/
abbrev clamp (x : ℝ) : ℝ := Set.projIcc (-1) 1 (by norm_num) x

theorem clamp_neg (x : ℝ) : clamp (-x) = -clamp x := by simp only [Set.coe_projIcc]; grind

/-- A point of the grid, moved into [-1, 1]. It is nearly always a sign. -/
def point (j : Grid N) : ℝ := clamp (((j : ℕ) - 1000 * N : ℝ) / N)

theorem abs_point_le (j : Grid N) : |point j| ≤ 1 := abs_le.2 (Set.projIcc _ _ _ _).2

/-- The grid is symmetric, so an odd function has mean zero. -/
theorem ex_odd {φ : ℝ → ℝ} (odd : ∀ x, φ (-x) = -φ x) : ((unif (Grid N)).ex fun j => φ (point j)) = 0 := by
  have reflect (j : Grid N) : point j.rev = -point j := by
    have : ((j.rev : ℕ) : ℝ) + (j : ℕ) = 2000 * N := by
      exact_mod_cast (by rw [Fin.val_rev]; omega : (j.rev : ℕ) + j = 2000 * N)
    rw [point, point, ← clamp_neg, ← neg_div]
    exact congrArg (fun t => clamp (t / _)) (by linarith)
  have := ex_unif_equiv Fin.revPerm fun j : Grid N => φ (point j)
  simp only [Fin.revPerm_apply, reflect, odd, Law.ex_neg] at this
  linarith

/-- The variance is nearly 1. -/
theorem le_ex_sq (hN : 0 < N) : 999 / 1000 ≤ (unif (Grid N)).ex fun j => point j ^ 2 := by
  have pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have each (j : Grid N) : 1 - (if (j : ℕ) ∈ Ico (999 * N) (1001 * N) then 1 else 0 : ℝ) ≤ point j ^ 2 := by
    split_ifs with h
    · linarith [sq_nonneg (point j)]
    have far : ((j : ℕ) - 1000 * N : ℝ) / N ≤ -1 ∨ 1 ≤ ((j : ℕ) - 1000 * N : ℝ) / N := by
      rw [mem_Ico] at h
      rw [div_le_iff₀ pos, le_div_iff₀ pos]
      rcases (by omega : (j : ℕ) ≤ 999 * N ∨ 1001 * N ≤ (j : ℕ)) with h | h
      · have : ((j : ℕ) : ℝ) ≤ 999 * N := by exact_mod_cast h
        left; linarith
      · have : (1001 * N : ℝ) ≤ (j : ℕ) := by exact_mod_cast h
        right; linarith
    rcases far with far | far
    · simp [point, clamp, Set.projIcc_of_le_left _ far]
    · simp [point, clamp, Set.projIcc_of_right_le _ far]
  refine le_trans ?_ (Law.ex_mono _ each)
  have count : ∑ j ∈ range (2000 * N + 1), (if j ∈ Ico (999 * N) (1001 * N) then 1 else 0 : ℝ) = (2 * N : ℕ) := by
    have : (range (2000 * N + 1)).filter (· ∈ Ico (999 * N) (1001 * N)) = Ico (999 * N) (1001 * N) := by
      ext j; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [sum_boole, this, Nat.card_Ico]
    exact congrArg _ (by omega)
  rw [Law.ex_sub, Law.ex_const, ex_unif,
    Fin.sum_univ_eq_sum_range (fun j : ℕ => (if j ∈ Ico (999 * N) (1001 * N) then 1 else 0 : ℝ)), count,
    Fintype.card_fin, le_sub_comm, div_le_iff₀ (Nat.cast_pos.2 (Nat.succ_pos _))]
  push_cast
  linarith

/-- **Integration by parts**, crudely: if `L` bounds the difference quotients of `h`, then |E X h(X)| ≤ 2001 E L(X). -/
theorem abs_ex_point_mul_le (hN : 0 < N) {h L : Grid N → ℝ} (nonneg : ∀ j, 0 ≤ L j)
    (step : ∀ i j, |point j - point i| ≤ 1 / N → |h j - h i| ≤ 1 / N * L i) :
    |(unif (Grid N)).ex fun j => point j * h j| ≤ 2001 * (unif (Grid N)).ex L := by
  have pos : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have walk (j : Grid N) : |h j - h 0| ≤ 1 / N * ∑ i ∈ univ.filter (· < j), L i := by
    induction j using Fin.induction with
    | zero => simp
    | succ j ih =>
      have next : univ.filter (· < j.succ) = insert j.castSucc (univ.filter (· < j.castSucc)) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
        omega
      have mesh : |point j.succ - point j.castSucc| ≤ 1 / N := by
        refine (Set.abs_projIcc_sub_projIcc _).trans_eq ?_
        simp [← sub_div]
      rw [next, sum_insert (by simp), mul_add]
      exact (abs_sub_le _ _ _).trans (add_le_add (step _ _ mesh) ih)
  have total : 1 / N * ∑ i, L i ≤ 2001 * (unif (Grid N)).ex L := by
    rw [ex_unif, Fintype.card_fin, ← mul_div_assoc, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun i _ => nonneg i)
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    push_cast
    linarith
  have centered : ((unif (Grid N)).ex fun j => point j * h 0) = 0 := ex_odd (φ := (· * h 0)) fun x => neg_mul _ _
  have := (unif (Grid N)).abs_ex_sub_le (φ := fun j => point j * h j) (ψ := fun j => point j * h 0)
    (e := fun _ => 1 / N * ∑ i, L i) fun j => by
      rw [← mul_sub, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (abs_point_le j)).trans ((walk j).trans ?_)
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => nonneg i)
        (by positivity)
  rw [centered, sub_zero, Law.ex_const] at this
  exact this.trans total

/-- The mean of a sine of a linear form in independent points of the grid, times one of the points. -/
theorem ex_point_mul_sin {α : Type} [Fintype α] [DecidableEq α] (c : α → ℝ) (a : α) :
    ((unif (α → Grid N)).ex fun X => point (X a) * sin (∑ b, c b * point (X b))) =
      ((unif (Grid N)).ex fun j => point j * sin (c a * point j)) *
        ∏ b ∈ univ.erase a, (unif (Grid N)).ex fun j => cos (c b * point j) := by
  simp only [← add_sum_erase _ _ (mem_univ a)]
  have ha := notMem_erase a (univ : Finset α)
  rw [unif_pi]
  generalize univ.erase a = s at ha
  induction s using Finset.induction_on with
  | empty => simpa using Law.ex_pi_apply (fun _ : α => unif (Grid N)) a fun j => point j * sin (c a * point j)
  | insert b s hb ih =>
    obtain ⟨ne, has⟩ := not_or.1 (mt mem_insert.2 ha)
    rw [prod_insert hb, mul_left_comm, ← ih has, ← Law.ex_const_mul (Law.pi _), Law.ex_pi_update _ b]
    refine Law.ex_congr _ fun X => ?_
    have others (j : Grid N) : ∑ i ∈ s, c i * point (Function.update X b j i) = ∑ i ∈ s, c i * point (X i) :=
      sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hb)]
    have odd := ex_odd (N := N) (φ := fun x => sin (c b * x)) fun x => by rw [mul_neg, sin_neg]
    simp only [sum_insert hb, others, Function.update_self, Function.update_of_ne ne, add_left_comm (c a * _)]
    simp only [sin_add (c b * _), Law.ex_const_mul, Law.ex_add, Law.ex_mul_const, odd]
    ring

end FourierGrowth.Forrelation
