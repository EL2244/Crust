import ReversibleCircuits.Ring.Neighbours
import ReversibleCircuits.Ring.Generation
/-!
# The ring removes half of every bias (Proposition 2.1)

The `i`-th move of the ring applies a uniform element of a group `Xᵢ`, here `(R.move i).group` (see `Ring.Moves`). This acts on
functions as the projection `average Xᵢ t`. The piece of `f` that it removes is `hᵢ f`, where `hᵢ = 1 - average Xᵢ t`, and the
length of that piece is `loss Xᵢ f` (see `Averaging`).

Let `H = ∑ hᵢ`. Only neighbouring moves can work against each other (Lemma 2.2), and they have cosine at most 1/4 (Lemma 2.3), so
every eigenvalue of `H` is 0 or at least 1/2: a bias fades fast or not at all. And the moves generate the alternating group
(Lemma 2.4), so every bias fades.
-/
noncomputable section
namespace ReversibleCircuits.WireRing
open Equiv Function Finset Matrix
open scoped MatrixOrder

variable {n m t : ℕ} [NeZero m] (R : WireRing n m) {f : Tuple n t → ℝ}

/-- The operator `H = ∑ hᵢ` on the functions of `t` strings. -/
def H (t : ℕ) : Matrix (Tuple n t) (Tuple n t) ℝ := ∑ i, (1 - average (R.move i).group t)

theorem dotProduct_H (f : Tuple n t → ℝ) : f ⬝ᵥ R.H t *ᵥ f = ∑ i, loss (R.move i).group f ^ 2 := by
  simp only [H, sum_mulVec, dotProduct_sum, sq_loss]

/-- Every non-zero eigenvalue of `H` is at least 1/2, by Lemma 2.2 (`gap_of_neighbours`) and Lemma 2.3 (`gap_of_pair`). -/
theorem fast_or_never (t : ℕ) : GapAboveZero (R.H t) (1 / 2) := by
  rw [show (1 / 2 : ℝ) = 1 - 2 * (1 / 4) by norm_num]
  refine gap_of_neighbours R.three_le (fun _ => (isStarProjection_average ..).one_sub) (fun i j hj hi => ?_) (R.gap_of_pair · t)
  -- Moves that are not neighbours act on disjoint wires.
  rcases eq_or_ne i j with rfl | ne
  · rfl
  have apart : Disjoint (R.block (i + 1) ∪ R.block i) (R.block (j + 1) ∪ R.block j) := by
    simp [R.disjoint, ne, hi, hj.symm]
  have := average_comm (t := t) fun π hπ σ hσ =>
    actingOn_commute apart ((R.move i).group_le_actingOn hπ) σ ((R.move j).group_le_actingOn hσ)
  exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right this)

/-- A function that does not fade at all is fixed by every even permutation, by Lemma 2.4 (`alternatingGroup_le`). So it is
constant on the tuples of distinct strings. -/
theorem constant_of_never (ht : t + 2 ≤ 2 ^ n) (never : R.H t *ᵥ f = 0) {x y : Tuple n t} (hx : Injective x)
    (hy : Injective y) : f y = f x := by
  have none := R.dotProduct_H f
  rw [never, dotProduct_zero, eq_comm, sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at none
  have fixed : R.generated ≤ symmetries f := iSup_le fun i => loss_eq_zero_iff.1 (by simpa using none i)
  obtain ⟨π, even, takes⟩ := alternatingGroup.exists_extending_pair (by simpa using ht) hx hy
  exact (funext takes : π • x = y) ▸ mem_symmetries.1 (fixed (R.alternatingGroup_le even)) x

/-- **Proposition 2.1.** In squared length, the pieces that the moves remove from a bias come to at least half of it. -/
theorem half_le_sum_loss (ht : t + 2 ≤ 2 ^ n) (hf : IsBias f) : 1 / 2 * l2Norm f ^ 2 ≤ ∑ i, loss (R.move i).group f ^ 2 := by
  rw [← dotProduct_H]
  refine (R.fast_or_never t).le_dotProduct
    (sum_nonneg fun _ _ => (isStarProjection_average ..).one_sub.nonneg).posSemidef.isHermitian fun g never => ?_
  exact hf.dotProduct_eq_zero (R.constant_of_never ht never)

end ReversibleCircuits.WireRing
