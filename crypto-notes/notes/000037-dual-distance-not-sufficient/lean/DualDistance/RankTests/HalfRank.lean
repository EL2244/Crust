import DualDistance.RankTests.Form
import Shared.Complexity.Math.F2
import Shared.LinearAlgebra.Forms
import Shared.Probability.Concentration.Binomial

/-!
# A uniform word has about half of the full rank, or more

This is Lemma 3.1(b), for bits. If both spaces of multipliers take all possible values on `I`, then in suitable
coordinates the syndrome matrix is a fixed matrix plus the bits `yₑ`, `e ∈ I`, on the diagonal. Each bit in turn gives a
nonzero pivot with probability at least one half. The paper follows a growing principal minor, and we eliminate the
pivots, which comes to the same thing.
-/

noncomputable section
namespace DualDistance
open Complexity Finset Matrix
variable {E F : Type} [Field F]

section Diagonal
variable [DecidableEq E] {I : Finset E} {a : E}

variable (F) in
/-- The diagonal matrix of the bits `yₑ` with `e ∈ I`. -/
def bitDiagonal (I : Finset E) (y : E → F2) : Matrix E E F := diagonal fun e => if e ∈ I ∧ y e = 1 then 1 else 0

theorem bitDiagonal_insert (ha : a ∉ I) (y : E → F2) (b : F2) :
    bitDiagonal F (insert a I) (Function.update y a b) = bitDiagonal F {a} (fun _ => b) + bitDiagonal F I y := by
  simp only [bitDiagonal, diagonal_add]
  congr 1 with e
  by_cases he : e = a <;> simp [he, ha]

variable [Fintype E]

/-- Eliminating a pivot outside `I` lowers the rank by one and leaves the bits where they are. -/
theorem exists_elimination {C : Matrix E E F} (ha : a ∉ I) (pivot : C a a ≠ 0) :
    ∃ C' : Matrix E E F, ∀ y, (C + bitDiagonal F I y).rank = 1 + (C' + bitDiagonal F I y).rank := by
  refine ⟨of fun i j => C i j - C i a * C a j / C a a, fun y => ?_⟩
  have row (j : E) : bitDiagonal F I y a j = 0 := by simp [bitDiagonal, diagonal_apply, ha]
  have column (i : E) : bitDiagonal F I y i a = 0 := by by_cases h : i = a <;> simp [bitDiagonal, h, ha]
  rw [add_comm 1]
  refine (rank_pivot_add_one (i := a) (j := a) (by simpa [row]) fun i j => ?_).symm
  simp only [Matrix.add_apply, of_apply, row, column]
  ring

/-- The rank of a fixed matrix plus uniform bits on the diagonal stochastically dominates a binomial variable. -/
theorem ex_rank_add_bitDiagonal_le (I : Finset E) (C : Matrix E E F) {φ : ℕ → ℝ} (hφ : Antitone φ) :
    ((unif (E → F2)).ex fun y => φ (C + bitDiagonal F I y).rank) ≤ (binomial #I (1 / 2)).ex φ := by
  induction I using Finset.induction_on generalizing C φ with
  | empty =>
    rw [card_empty, binomial_zero]
    exact Law.ex_le_const _ fun _ => hφ (Nat.zero_le _)
  | insert a I ha ih =>
    have gain (C : Matrix E E F) (pivot : C a a ≠ 0) : ((unif (E → F2)).ex fun y => φ (C + bitDiagonal F I y).rank) ≤
        (binomial #I (1 / 2)).ex fun k => φ (1 + k) := by
      obtain ⟨C', hC'⟩ := exists_elimination ha pivot
      simpa only [hC'] using ih C' (φ := fun k => φ (1 + k)) fun _ _ h => hφ (by omega)
    rw [card_insert_of_notMem ha, binomial_succ, Law.ex_bind, ex_coin (by norm_num) (by norm_num), unif_fun,
      Law.ex_pi_update _ a, Law.ex_comm, ex_unif, F2.sum_univ, ← unif_pi]
    simp only [bitDiagonal_insert ha, ← add_assoc, Law.ex_map, ite_true, Bool.false_eq_true, ite_false, zero_add,
      ZMod.card, Nat.cast_ofNat]
    -- At least one value of the new bit makes the new diagonal entry nonzero.
    by_cases h : C a a = 0
    · linarith [gain (C + bitDiagonal F {a} fun _ => 1) (by simp [bitDiagonal, h]),
        ih (C + bitDiagonal F {a} fun _ => 0) hφ]
    · linarith [gain (C + bitDiagonal F {a} fun _ => 0) (by simp [bitDiagonal, h]),
        ih (C + bitDiagonal F {a} fun _ => 1) hφ]

/-- If the vectors of the equations in `I` are unit vectors, then their bits land on the diagonal. -/
theorem syndrome_eq_add_bitDiagonal {u v : E → E → F} (hu : ∀ i, ∀ e ∈ I, u e i = if e = i then 1 else 0)
    (hv : ∀ j, ∀ e ∈ I, v e j = if e = j then 1 else 0) (y z : E → F2) :
    syndrome u v (fun e => if e ∈ I then y e else z e) =
      syndrome u v (fun e => if e ∈ I then 0 else z e) + bitDiagonal F I y := by
  ext i j
  rw [Matrix.add_apply, syndrome_apply, syndrome_apply, sum_filter, sum_filter,
    ← Fintype.sum_ite_eq' i fun _ => bitDiagonal F I y i j, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ I
  · rw [hu i e he, hv j e he]
    obtain rfl | hi := eq_or_ne e i
    · by_cases hy : y e = 1 <;> simp [bitDiagonal, diagonal_apply, he, hy]
    · simp [hi]
  · obtain rfl | hi := eq_or_ne e i
    · simp [bitDiagonal, diagonal_apply, he]
    · simp [he, hi]

end Diagonal

variable [Fintype E] {B B' : LinearCode F E} {I : Finset E}

/-- **Lemma 3.1(b).** If both spaces take all possible values on `I`, then for uniform bits `y` the rank of `S_y`
stochastically dominates `Bin(|I|, 1/2)`. -/
theorem ex_syndromeRank_le_ex_binomial [Finite F] [CharP F 2] (h : FreeOn B I) (h' : FreeOn B' I) {φ : ℕ → ℝ}
    (hφ : Antitone φ) : ((unif (E → F2)).ex fun y => φ (syndromeRank B B' y)) ≤ (binomial #I (1 / 2)).ex φ := by
  classical
  choose β mem unit using fun i => h fun e => if e = i then 1 else 0
  choose β' mem' unit' using fun j => h' fun e => if e = j then 1 else 0
  have rank_le (y : E → F2) : (syndrome (fun e i => β i e) (fun e j => β' j e) y).rank ≤ syndromeRank B B' y := by
    rw [rank_syndrome, multipliers_eq_span, multipliers_eq_span]
    exact syndromeRank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 mem))
      (Submodule.span_le.2 (Set.range_subset_iff.2 mem')) y
  -- Fix the bits outside `I`.
  rw [unif_pi, ← Law.pi_resample _ (· ∈ I), ← unif_pi, Law.ex_bind]
  refine Law.ex_le_const _ fun z => le_trans (Law.ex_mono _ fun y => hφ (rank_le y)) ?_
  have diagonal (y : E → F2) := congrArg (φ ∘ rank) (syndrome_eq_add_bitDiagonal unit unit' y z)
  exact (Law.ex_congr (unif (E → F2)) diagonal).trans_le (ex_rank_add_bitDiagonal_le I _ hφ)

/-- Lemma 3.1(b) with Hoeffding's inequality: the rank is rarely much below `|I| / 2`. -/
theorem pr_syndromeRank_le_of_freeOn [Finite F] [CharP F 2] (h : FreeOn B I) (h' : FreeOn B' I) {ε : ℝ} (hε : 0 ≤ ε) :
    ((unif (E → F2)).pr fun y => syndromeRank B B' y ≤ #I * (1 / 2 - ε)) ≤ Real.exp (-(2 * #I * ε ^ 2)) := by
  refine le_trans ?_ (hoeffding_binomial_lower (p := 1 / 2) (by norm_num) (by norm_num) #I hε)
  rw [Law.pr_eq, Law.pr_eq]
  refine ex_syndromeRank_le_ex_binomial h h' (φ := fun k => if k ≤ #I * (1 / 2 - ε) then 1 else 0) fun k l hkl => ?_
  have : (k : ℝ) ≤ l := by exact_mod_cast hkl
  dsimp only
  split_ifs <;> linarith

end DualDistance
