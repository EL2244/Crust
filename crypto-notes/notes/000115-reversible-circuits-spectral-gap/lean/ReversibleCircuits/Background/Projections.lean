import Shared.LinearAlgebra.Projections
import Shared.LinearAlgebra.VectorNorm
import Shared.LinearAlgebra.Determinant
/-!
# Sums and products of orthogonal projections

Three facts of linear algebra, with no circuits in them: the angle between two projections gives a gap for the sum of their
complements; gaps for neighbours give a gap for a whole ring of projections (Lemma 2.2); and the detectability lemma passes from
the sum of the complements of some projections to the product of the projections.
-/
namespace ReversibleCircuits
open Matrix Finset
open scoped MatrixOrder

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {A P Q : Matrix Ω Ω ℝ} {γ κ : ℝ}

/-- Every non-zero eigenvalue of `A` is at least `γ`. -/
def GapAboveZero (A : Matrix Ω Ω ℝ) (γ : ℝ) : Prop := ∀ c ∈ spectrum ℝ A, c ≠ 0 → γ ≤ c

theorem gapAboveZero_iff (hA : A.PosSemidef) : GapAboveZero A γ ↔ γ • A ≤ A * A := by
  rw [hA.smul_le_mul_self_iff, GapAboveZero, hA.isHermitian.spectrum_real_eq_range_eigenvalues, Set.forall_mem_range]

/-- Orthogonally to its kernel, the quadratic form of `A` is at least its least non-zero eigenvalue times the squared
length. -/
theorem GapAboveZero.le_dotProduct (gap : GapAboveZero A γ) (hA : A.IsHermitian) {f : Ω → ℝ}
    (perp : ∀ g, A *ᵥ g = 0 → g ⬝ᵥ f = 0) : γ * l2Norm f ^ 2 ≤ f ⬝ᵥ A *ᵥ f := by
  have d := hA.isDiagonalization
  have form : f ⬝ᵥ A *ᵥ f = _ := d.re_dotProduct_mulVec_eq f
  rw [form, l2Norm_sq, ← d.sum_norm_sq, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases zero : hA.eigenvalues i = 0
  · have : (hA.eigenvectorsᴴ *ᵥ f) i = 0 := perp (hA.eigenvectorsᵀ i) (by rw [d.mulVec_col, zero, zero_smul])
    rw [this]
    simp
  · exact mul_le_mul_of_nonneg_right (gap _ (hA.eigenvalues_mem_spectrum_real i) zero) (sq_nonneg _)

/-! ## Two projections -/

/-- The eigenvalues of `Q P` on the range of `Q` are the squared cosines of the angles between the two ranges. If those other
than 1 are at most `κ²`, then the two complementary projections together have a gap of `1 - κ`. -/
theorem gap_of_cosine (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hκ : 0 ≤ κ)
    (cosine : ∀ (p : ℝ) g, g ≠ 0 → Q *ᵥ g = g → Q *ᵥ P *ᵥ g = p • g → p = 1 ∨ p ≤ κ ^ 2) :
    GapAboveZero ((1 - P) + (1 - Q)) (1 - κ) := by
  intro e mem he
  obtain ⟨f, hf, eigen⟩ := mem_spectrum_iff_exists_eigenvector.1 mem
  obtain ⟨c, rfl⟩ : ∃ c, e = 1 - c := ⟨1 - e, by ring⟩
  by_contra! small
  have pos : 0 < c := by linarith
  have sum : P *ᵥ f + Q *ᵥ f = f + c • f := funext fun x => by
    have := congrFun eigen x
    simp only [add_mulVec, sub_mulVec, one_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linarith
  have PQ : P *ᵥ Q *ᵥ f = c • P *ᵥ f := by
    simpa only [mulVec_add, mulVec_smul, hP.mulVec_mulVec_self, add_right_inj] using congrArg (P *ᵥ ·) sum
  have QP : Q *ᵥ P *ᵥ f = c • Q *ᵥ f := by
    rw [add_comm] at sum
    simpa only [mulVec_add, mulVec_smul, hQ.mulVec_mulVec_self, add_right_inj] using congrArg (Q *ᵥ ·) sum
  have nonzero : Q *ᵥ f ≠ 0 := fun zero => by
    rw [zero, mulVec_zero, eq_comm, smul_eq_zero, or_iff_right pos.ne'] at PQ
    have : (1 + c) • f = 0 := by rw [add_smul, one_smul, ← sum, PQ, zero, add_zero]
    exact hf ((smul_eq_zero.1 this).resolve_left (by positivity))
  -- So `Q f` is an eigenvector of `Q P`, with eigenvalue `c²`.
  rcases cosine (c ^ 2) _ nonzero (hQ.mulVec_mulVec_self f) (by rw [PQ, mulVec_smul, QP, smul_smul, sq]) with one | le
  · exact he (by rw [(pow_eq_one_iff_of_nonneg pos.le two_ne_zero).1 one, sub_self])
  · linarith [le_of_pow_le_pow_left₀ two_ne_zero hκ le]

/-! ## A ring of projections -/

/-- **Lemma 2.2.** Let projections `h i` stand in a ring, and commute unless they are neighbours. If every two neighbours have
a gap of `1 - κ`, then the whole ring has a gap of `1 - 2 κ`, however long it is. -/
theorem gap_of_neighbours {m : ℕ} [NeZero m] (hm : 3 ≤ m) {h : ZMod m → Matrix Ω Ω ℝ} (proj : ∀ i, IsStarProjection (h i))
    (far : ∀ i j, j ≠ i + 1 → i ≠ j + 1 → Commute (h i) (h j))
    (near : ∀ i, GapAboveZero (h i + h (i + 1)) (1 - κ)) : GapAboveZero (∑ i, h i) (1 - 2 * κ) := by
  have ne_zero (k : ℕ) (h0 : 0 < k) (h3 : k < 3) : (k : ZMod m) ≠ 0 := fun e =>
    Nat.not_dvd_of_pos_of_lt h0 (by omega) ((ZMod.natCast_eq_zero_iff k m).1 e)
  have one : (1 : ZMod m) ≠ 0 := mod_cast ne_zero 1 (by omega) (by omega)
  have two : (2 : ZMod m) ≠ 0 := mod_cast ne_zero 2 (by omega) (by omega)
  have shift (F : ZMod m → Matrix Ω Ω ℝ) : ∑ i, F (i + 1) = ∑ i, F i := Equiv.sum_comp (.addRight 1) F
  -- Neighbours can work against each other only a little.
  have cross (i) : -κ • (h i + h (i + 1)) ≤ h i * h (i + 1) + h (i + 1) * h i := by
    have := (gapAboveZero_iff ((proj i).posSemidef.add (proj (i + 1)).posSemidef)).1 (near i)
    rw [← sub_nonneg] at this ⊢
    refine this.trans_eq ?_
    simp only [add_mul, mul_add, (proj _).mul_self, sub_smul, one_smul, neg_smul]
    abel
  -- The others cannot at all.
  have row (i) : h i + (h i * h (i + 1) + h i * h (i - 1)) ≤ ∑ j, h i * h j :=
    calc _ = ∑ j ∈ {i, i + 1, i - 1}, h i * h j := by
          rw [sum_insert (by simp [one, eq_sub_iff_add_eq]), sum_pair fun e => two (by linear_combination e), (proj i).mul_self]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ hj =>
          ((proj i).mul (proj j) (far i j (fun e => hj (by simp [e])) fun e => hj (by simp [e]))).nonneg
  rw [gapAboveZero_iff (sum_nonneg fun i _ => (proj i).nonneg).posSemidef]
  calc (1 - 2 * κ) • ∑ i, h i = ∑ i, (h i + -κ • (h i + h (i + 1))) := by
        rw [sum_add_distrib, ← smul_sum, sum_add_distrib, shift, show 1 - 2 * κ = 1 + (-κ + -κ) by ring, add_smul, add_smul,
          one_smul, smul_add]
    _ ≤ ∑ i, (h i + (h i * h (i + 1) + h (i + 1) * h i)) := sum_le_sum fun i _ => add_le_add le_rfl (cross i)
    _ = ∑ i, (h i + (h i * h (i + 1) + h i * h (i - 1))) := by
        simp only [sum_add_distrib, ← shift fun i => h i * h (i - 1), add_sub_cancel_right]
    _ ≤ ∑ i, ∑ j, h i * h j := sum_le_sum fun i _ => row i
    _ = (∑ i, h i) * ∑ i, h i := (sum_mul_sum ..).symm

/-! ## The detectability lemma -/

variable {ι : Type} [DecidableEq ι] {P : ι → Matrix Ω Ω ℝ} {meets : ι → Finset ι}

/-- Apply the projections of the list `L` to `f`, from right to left, and let `w j` be the length that `P j` cuts off. Just after
`P i` is applied it fixes the vector, and only the projections that do not commute with it can disturb this. -/
theorem exists_cuts (proj : ∀ i, IsStarProjection (P i)) (comm : ∀ i, ∀ j ∉ meets i, Commute (P i) (P j)) (f : Ω → ℝ)
    {L : List ι} (nodup : L.Nodup) :
    ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j ∈ L.toFinset, w j ^ 2 = l2Norm f ^ 2 - l2Norm ((L.map P).prod *ᵥ f) ^ 2 ∧
      ∀ i ∈ L, l2Norm ((1 - P i) *ᵥ (L.map P).prod *ᵥ f) ≤ ∑ j ∈ L.toFinset, if j ∈ meets i then w j else 0 := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons k L ih =>
    obtain ⟨new, nodup⟩ := List.nodup_cons.1 nodup
    obtain ⟨w, nonneg, total, disturbed⟩ := ih nodup
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec]
    generalize (L.map P).prod *ᵥ f = g at *
    let w' := Function.update w k (l2Norm (g - P k *ᵥ g))
    have nonneg' (j) : 0 ≤ w' j := by
      by_cases e : j = k <;> simp [w', e, nonneg, l2Norm_nonneg]
    have split (F : ι → ℝ → ℝ) :
        ∑ j ∈ (k :: L).toFinset, F j (w' j) = F k (l2Norm (g - P k *ᵥ g)) + ∑ j ∈ L.toFinset, F j (w j) := by
      rw [List.toFinset_cons, sum_insert (by simpa)]
      exact congrArg₂ _ (by simp [w']) (sum_congr rfl fun j hj => by
        simp [w', ne_of_mem_of_not_mem (List.mem_toFinset.1 hj) new])
    refine ⟨w', nonneg', ?_, List.forall_mem_cons.2 ⟨?_, fun i hi => ?_⟩⟩
    · rw [split fun _ x => x ^ 2]
      linarith [(proj k).l2Norm_sq_add_l2Norm_sq g]
    · rw [mulVec_mulVec, (proj k).one_sub_mul_self, zero_mulVec, l2Norm_zero]
      exact sum_nonneg fun j _ => by split_ifs; exacts [nonneg' j, le_rfl]
    · rw [split fun j x => if j ∈ meets i then x else 0]
      refine le_trans ?_ (add_le_add le_rfl (disturbed i hi))
      split_ifs with near
      · have := (proj i).one_sub.l2Norm_mulVec_le (g - P k *ᵥ g)
        rw [mulVec_sub, l2Norm_sub_comm] at this
        linarith [l2Norm_sub_l2Norm_le ((1 - P i) *ᵥ P k *ᵥ g) ((1 - P i) *ᵥ g)]
      · rw [mulVec_mulVec, ((Commute.one_left _).sub_left (comm i k near)).eq, ← mulVec_mulVec, zero_add]
        exact (proj k).l2Norm_mulVec_le _

/-- **The detectability lemma.** Let each projection fail to commute with at most `d` others, and apply them all, in any order.
If a vector comes through with nearly all its length, then the result is nearly fixed by every one of them. -/
theorem detectability [Fintype ι] {d : ℕ} (proj : ∀ i, IsStarProjection (P i)) (comm : ∀ i, ∀ j ∉ meets i, Commute (P i) (P j))
    (symm : ∀ i j, j ∈ meets i ↔ i ∈ meets j) (few : ∀ i, #(meets i) ≤ d) {L : List ι} (nodup : L.Nodup) (all : ∀ i, i ∈ L)
    {f g : Ω → ℝ} (hg : g = (L.map P).prod *ᵥ f) :
    ∑ i, l2Norm ((1 - P i) *ᵥ g) ^ 2 ≤ d ^ 2 * (l2Norm f ^ 2 - l2Norm g ^ 2) := by
  obtain ⟨w, -, total, disturbed⟩ := exists_cuts proj comm f nodup
  rw [← hg, show L.toFinset = univ from eq_univ_of_forall (by simpa)] at total disturbed
  calc ∑ i, l2Norm ((1 - P i) *ᵥ g) ^ 2 ≤ ∑ i, (∑ j ∈ meets i, w j) ^ 2 :=
        sum_le_sum fun i _ => pow_le_pow_left₀ (l2Norm_nonneg _) (by simpa using disturbed i (all i)) 2
    _ ≤ ∑ i, d * ∑ j ∈ meets i, w j ^ 2 :=
        sum_le_sum fun i _ => sq_sum_le_card_mul_sum_sq.trans (by gcongr; exact few i)
    _ = d * ∑ j, #(meets j) * w j ^ 2 := by
        rw [← mul_sum, sum_comm' (t' := univ) (s' := meets) fun i j => by simp [symm i j]]
        simp
    _ ≤ d * ∑ j, d * w j ^ 2 := by gcongr with j; exact few j
    _ = _ := by rw [← mul_sum, total]; ring

end ReversibleCircuits
