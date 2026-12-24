import FregeModP.Counting.Overlap.Plancherel
import FregeModP.Counting.Overlap.Estimates
/-!
# The vectors w_r change slowly (Section 10.2)

Up to a known factor, the inner product of w_r and w_(r+b) is the probability P that `b` consecutive entries, from `r`
on, all lie in the top row of the tableau of a random permutation. We bound P from below by comparing two moments of
Y, the number of entries in the top row among `L` consecutive ones. The second moment is large by a direct count, and
the moment of order `b` is at most L^b P.

Entries are counted from zero. Step 1 exchanges consecutive entries, where the paper moves letters in lattice words.
-/
noncomputable section
namespace FregeModP
open Finset Real
open scoped Nat

namespace Overlap
variable {n : ℕ} {η : YoungDiagram}

/-- The inner product is at least P r^(b/2), which is (10.1). -/
theorem topProb_le_overlap (r b : ℕ) : topProb (r + b) (Ico r (r + b)) * √r ^ b ≤ overlap r (r + b) := by
  have pos (k : ℕ) : 0 < √(k !) := sqrt_pos.2 (mod_cast k.factorial_pos)
  have inner : overlap r (r + b) = topProb (r + b) (Ico r (r + b)) * (√(r + b)! / √(r !)) := by
    simp only [topProb_eq, topCount_last]
    rw [← sum_subset (tails_subset r b) fun η _ h => by simp [tailCount_of_notMem h], sum_div, sum_mul]
    refine sum_congr rfl fun η _ => ?_
    have square := sq_sqrt (Nat.cast_nonneg (r + b)!)
    have := pos r
    have := pos (r + b)
    simp only [tailVector]
    field_simp
    rw [square]
  have factorials : √r ^ b * √(r !) ≤ √(r + b)! := by
    refine le_sqrt_of_sq_le ?_
    rw [mul_pow, pow_right_comm, sq_sqrt (Nat.cast_nonneg _), sq_sqrt (Nat.cast_nonneg _), mul_comm]
    exact mod_cast (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left r.le_succ b)).trans Nat.factorial_mul_pow_le_factorial
  rw [inner]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (pos r)).2 factorials) (topProb_nonneg _ _)

/-! ## Step 1: smaller entries are more likely to lie in the top row

These are the two cases of (10.2) that are used. -/

/-- For each shape, the last entry is the least likely to lie in the top row. -/
theorem last_least_likely {i : ℕ} (hi : i ≤ n) : topCount (n + 1) η {n} ≤ topCount (n + 1) η {i} := by
  induction hi using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ i hi ih => exact ih.trans (topCount_succ_le (notMem_empty _) (notMem_empty _) (by omega))

/-- For each shape, among the sets of `b` entries from `r` on, the first is the most likely to lie in the top row. -/
theorem first_most_likely {r b : ℕ} {A : Finset ℕ} (sub : A ⊆ Ico r n) (size : #A = b) :
    topCount n η A ≤ topCount n η (Ico r (r + b)) := by
  induction total : ∑ i ∈ A, i using Nat.strong_induction_on generalizing A with | _ _ ih => ?_
  by_cases hole : ∃ i, r ≤ i ∧ i ∉ A ∧ i + 1 ∈ A
  -- If an entry can move down by one, move it.
  · obtain ⟨i, hi, out, mem⟩ := hole
    have lt := (mem_Ico.1 (sub mem)).2
    have out' : i ∉ A.erase (i + 1) := mt mem_of_mem_erase out
    have moved := topCount_succ_le (η := η) out' (notMem_erase _ _) lt
    rw [insert_erase mem] at moved
    refine moved.trans (ih _ ?_ (insert_subset (mem_Ico.2 ⟨hi, by omega⟩) ((erase_subset _ _).trans sub)) ?_ rfl)
    · rw [← total, sum_insert out', ← add_sum_erase A (fun i => i) mem]
      omega
    · rw [card_insert_of_notMem out', card_erase_add_one mem, size]
  -- Otherwise the entries are consecutive.
  · have closed {j : ℕ} (hj : j ∈ A) : Icc r j ⊆ A := fun i hi => by
      obtain ⟨lower, upper⟩ := mem_Icc.1 hi
      clear hi
      induction upper using Nat.decreasingInduction with
      | self => exact hj
      | of_succ i _ ih => exact not_not.1 fun out => hole ⟨i, lower, out, ih (by omega)⟩
    have : A ⊆ Ico r (r + b) := fun j hj => by
      have few := card_le_card (closed hj)
      rw [Nat.card_Icc] at few
      have := mem_Ico.1 (sub hj)
      exact mem_Ico.2 (by omega)
    rw [← eq_of_subset_of_card_le this (by simp [size])]

/-- The paper's Y: the number of entries from `r` on that lie in the top row. -/
def lateEntries (r : ℕ) (T : StandardTableau n) : ℕ := #{i ∈ Ico r n | i ∈ topRow T}

/-! ## Step 2: the second moment is large -/

/-- For each shape λ, the mean of Y is at least L f^(λ⁻) / f^λ. -/
theorem le_sum_lateEntries {r L : ℕ} (h : r + L = n + 1) :
    L * tailCount n η ≤ ∑ T : StandardTableau (n + 1) with T.shape.tail = η, lateEntries r T :=
  calc L * tailCount n η
      = ∑ _i ∈ Ico r (n + 1), topCount (n + 1) η {n} := by
        rw [← topCount_last n 1, sum_const, smul_eq_mul, Nat.card_Ico, Nat.Ico_succ_singleton]
        congr 1
        omega
    _ ≤ ∑ i ∈ Ico r (n + 1), topCount (n + 1) η {i} :=
        sum_le_sum fun i hi => last_least_likely (Nat.le_of_lt_succ (mem_Ico.1 hi).2)
    _ = ∑ T : StandardTableau (n + 1) with T.shape.tail = η, lateEntries r T := by
        simp only [topCount, ← filter_filter, singleton_subset_iff, lateEntries, card_filter]
        exact sum_comm

/-- **E[Y²] ≥ L²/M.** For each shape the mean square is at least the square of the mean, and the squares of the
numbers f^(λ⁻) add up to (M - 1)!. -/
theorem second_moment {r L M : ℕ} (h : r + L = M) (pos : 0 < M) :
    (L : ℝ) ^ 2 / M ≤ ∑ T : StandardTableau M, plancherel T * (lateEntries r T : ℝ) ^ 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  have count : L ^ 2 * n ! ≤ ∑ η ∈ tails (n + 1),
      tailCount (n + 1) η * ∑ T : StandardTableau (n + 1) with T.shape.tail = η, lateEntries r T ^ 2 :=
    calc L ^ 2 * n !
        = ∑ η ∈ tails n, (L * tailCount n η) ^ 2 := by simp only [← sum_tailCount_sq, mul_sum, mul_pow]
      _ ≤ ∑ η ∈ tails (n + 1), (L * tailCount n η) ^ 2 := sum_le_sum_of_subset (tails_subset n 1)
      _ ≤ _ := sum_le_sum fun η _ => (Nat.pow_le_pow_left (le_sum_lateEntries h) 2).trans sq_sum_le_card_mul_sum_sq
  have ratio : (L : ℝ) ^ 2 / (n + 1 : ℕ) = L ^ 2 * n ! / (n + 1)! := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_div_mul_right _ _ (mod_cast n.factorial_ne_zero)]
  rw [expectation_by_shape, ratio]
  exact div_le_div_of_nonneg_right (mod_cast count) (Nat.cast_nonneg _)

/-! ## Step 3: the moment of order b -/

/-- Each set of `b` of the `L` entries lies in the top row with probability at most P. -/
theorem binomial_moment {r L b : ℕ} (h : b ≤ L) :
    ∑ T : StandardTableau (r + L), plancherel T * (lateEntries r T).choose b ≤
      L.choose b * topProb (r + b) (Ico r (r + b)) := by
  have subsets (T : StandardTableau (r + L)) :
      (lateEntries r T).choose b = #{A ∈ (Ico r (r + L)).powersetCard b | A ⊆ topRow T} := by
    rw [lateEntries, ← card_powersetCard, filter_mem_eq_inter]
    congr 1
    ext A
    simp only [mem_filter, mem_powersetCard, subset_inter_iff]
    tauto
  calc ∑ T : StandardTableau (r + L), plancherel T * (lateEntries r T).choose b
      = ∑ A ∈ (Ico r (r + L)).powersetCard b, topProb (r + L) A := by
        simp only [subsets, ← sum_boole, mul_sum]
        exact sum_comm
    _ ≤ ∑ _A ∈ (Ico r (r + L)).powersetCard b, topProb (r + L) (Ico r (r + b)) := by
        refine sum_le_sum fun A hA => ?_
        rw [topProb_eq, topProb_eq]
        gcongr with η
        exact first_most_likely (mem_powersetCard.1 hA).1 (mem_powersetCard.1 hA).2
    _ = L.choose b * topProb (r + b) (Ico r (r + b)) := by
        rw [topProb_of_le (fun i hi => (mem_Ico.1 hi).2) (Nat.add_le_add_left h r)]
        simp

/-- **E[Y'^b] ≤ L^b P**, where Y' = max(Y - b, 0). -/
theorem moment_le {r L b : ℕ} (h : b ≤ L) :
    ∑ T : StandardTableau (r + L), plancherel T * ((lateEntries r T - b : ℕ) : ℝ) ^ b ≤
      L ^ b * topProb (r + b) (Ico r (r + b)) := by
  have lower (y : ℕ) : ((y - b : ℕ) : ℝ) ^ b ≤ b ! * y.choose b := by
    have := (Nat.pow_le_pow_left (Nat.sub_le_sub_right y.le_succ b) b).trans (y.pow_sub_le_descFactorial b)
    exact mod_cast y.descFactorial_eq_factorial_mul_choose b ▸ this
  have upper : (b ! : ℝ) * L.choose b ≤ L ^ b :=
    mod_cast L.descFactorial_eq_factorial_mul_choose b ▸ L.descFactorial_le_pow b
  calc ∑ T : StandardTableau (r + L), plancherel T * ((lateEntries r T - b : ℕ) : ℝ) ^ b
      ≤ b ! * ∑ T : StandardTableau (r + L), plancherel T * (lateEntries r T).choose b := by
        simp only [mul_sum, mul_left_comm (b ! : ℝ)]
        exact sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (lower _) (plancherel_nonneg T)
    _ ≤ b ! * (L.choose b * topProb (r + b) (Ico r (r + b))) :=
        mul_le_mul_of_nonneg_left (binomial_moment h) (Nat.cast_nonneg _)
    _ ≤ L ^ b * topProb (r + b) (Ico r (r + b)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right upper (topProb_nonneg _ _)

/-- **The two moments compared**, with δ = b^(1/2) r^(-1/4). -/
theorem pow_le_overlap {r b : ℕ} {δ : ℝ} (hr : 1 ≤ r) (hb : 2 ≤ b) (pos : 0 ≤ δ) (small : δ ≤ 1 / 2)
    (hδ : δ ^ 2 * √r = b) : (1 - 2 * δ) ^ b ≤ overlap r (r + b) := by
  obtain ⟨L, long, mean⟩ := exists_length hr (by omega) pos small hδ
  have second := second_moment (r := r) (L := L) rfl (by omega)
  rw [Nat.cast_add] at second
  have : 0 ≤ 1 - 2 * δ := by linarith
  have moments : (L * ((1 - 2 * δ) / √r)) ^ b ≤ L ^ b * topProb (r + b) (Ico r (r + b)) :=
    (pow_le_moment hb plancherel_nonneg (sum_plancherel _) (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
      (by positivity) b.cast_nonneg (fun _ => mod_cast le_tsub_add) (mean.trans second)).trans (moment_le long)
  have L_pos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have root_pos : 0 < √r := sqrt_pos.2 (mod_cast hr)
  rw [mul_pow] at moments
  have probability := le_of_mul_le_mul_left moments (pow_pos L_pos b)
  rw [div_pow, div_le_iff₀ (pow_pos root_pos b)] at probability
  exact probability.trans (topProb_le_overlap r b)

end Overlap

/-- **Lemma 10.2.** The vectors w_r and w_(r+b) are close when `b` is small compared with r^(1/6). -/
theorem overlap_ge {r b : ℕ} (hr : 1 ≤ r) (hb : 2 ≤ b) :
    1 - 2 * (b : ℝ) ^ (3 / 2 : ℝ) * (r : ℝ) ^ (-1 / 4 : ℝ) ≤ overlap r (r + b) := by
  have r_pos : (0 : ℝ) < r := mod_cast hr
  have two_le : (2 : ℝ) ≤ b := mod_cast hb
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = √b * (r : ℝ) ^ (-1 / 4 : ℝ) := ⟨_, rfl⟩
  have pos : 0 ≤ δ := hδ ▸ mul_nonneg (sqrt_nonneg _) (rpow_nonneg r_pos.le _)
  have square : δ ^ 2 * √r = b := by
    rw [hδ, mul_pow, sq_sqrt b.cast_nonneg, mul_assoc, sq, sqrt_eq_rpow, ← rpow_add r_pos, ← rpow_add r_pos]
    norm_num
  have loss : 2 * (b : ℝ) ^ (3 / 2 : ℝ) * (r : ℝ) ^ (-1 / 4 : ℝ) = b * (2 * δ) := by
    rw [hδ, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add (by linarith), rpow_one, sqrt_eq_rpow]
    ring
  rw [loss]
  rcases le_total δ (1 / 2) with small | large
  · have bernoulli := one_add_mul_le_pow (a := -(2 * δ)) (by linarith) b
    rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at bernoulli
    exact bernoulli.trans (Overlap.pow_le_overlap hr hb pos small square)
  · have : 0 ≤ overlap r (r + b) := sum_nonneg fun η _ => mul_nonneg (tailVector_nonneg _ η) (tailVector_nonneg _ η)
    linarith [mul_le_mul_of_nonneg_right two_le pos]

end FregeModP
