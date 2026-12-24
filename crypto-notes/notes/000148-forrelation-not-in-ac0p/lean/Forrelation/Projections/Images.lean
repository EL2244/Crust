import Forrelation.Projections.GradedPieces

/-!
# The score of a projection (equation (11.4) and Lemma 11.6)

For a projection, the graded piece `β(r, r)` counts the leading terms of degree `r` in the image. The generating function of
these pieces is the new score. It has three properties:

* at `q = 1` it is exactly the rank;
* doubling the weights of the free variables squares `q`;
* if two projections differ by a matrix of square zero, their scores differ by `1 - q` times a signed sum of generating
  functions of graded pieces.
-/

noncomputable section
namespace Forrelation.Projections
open Finset Matrix
open Complexity (Restriction)

variable {K : Type} [Field K]

/-! ## A subspace, filtered by degree -/

section Filtration
variable {m : Type} [Finite m] {W : Submodule K (m → K)} {S : Set m} {δ δ' : m → ℕ}

/-- The dimension of the part of `W` in degrees less than `r`. -/
def below (W : Submodule K (m → K)) (δ : m → ℕ) (r : ℕ) : ℝ := dim (W ⊓ Pi.spanSubset K {t | δ t < r})

@[simp] theorem below_zero : below W δ 0 = 0 :=
  (congrArg dim (bot_unique fun _ mem => funext fun t => Pi.mem_spanSubset_iff.1 mem.2 t (Nat.not_lt_zero _))).trans dim_bot

theorem below_congr (hW : W ≤ Pi.spanSubset K S) {r r' : ℕ} (same : ∀ t ∈ S, δ t < r ↔ δ' t < r') :
    below W δ r = below W δ' r' :=
  congrArg dim <| Submodule.ext fun v => and_congr_right fun mem => by
    have inside := Pi.mem_spanSubset_iff.1 (hW mem)
    simp only [SetLike.mem_coe, Pi.mem_spanSubset_iff]
    grind

/-- An affine change of the degrees is a substitution in the generating function of the leading terms. -/
theorem sum_below_affine (hW : W ≤ Pi.spanSubset K S) {γ c N : ℕ} (pos : 0 < γ) (affine : ∀ t ∈ S, δ' t = γ * δ t + c)
    (bounded : ∀ t, δ' t < N) (q : ℝ) : ∑ r ∈ range N, q ^ r * (below W δ' (r + 1) - below W δ' r) =
      q ^ c * ∑ r ∈ range N, (q ^ γ) ^ r * (below W δ (r + 1) - below W δ r) := by
  have occurs {δ : m → ℕ} {r : ℕ} (ne : below W δ (r + 1) - below W δ r ≠ 0) : ∃ t ∈ S, δ t = r := by
    by_contra! absent
    exact ne (sub_eq_zero.2 (below_congr hW fun t mem => by have := absent t mem; omega))
  have term (r : ℕ) : q ^ c * ((q ^ γ) ^ r * (below W δ (r + 1) - below W δ r)) =
      q ^ (γ * r + c) * (below W δ' (γ * r + c + 1) - below W δ' (γ * r + c)) := by
    rw [below_congr hW (δ' := δ') (r := r + 1) (r' := γ * r + c + 1)
        fun t mem => by simp [affine t mem, Nat.lt_succ_iff, pos],
      below_congr hW (δ' := δ') (r := r) (r' := γ * r + c) fun t mem => by simp [affine t mem, pos]]
    ring
  rw [mul_sum]
  refine (sum_bij_ne_zero (fun r _ _ => γ * r + c) (fun r _ ne => ?_) (fun _ _ _ _ _ _ e => ?_) (fun r' _ ne => ?_)
    fun r _ _ => term r).symm
  · obtain ⟨t, mem, rfl⟩ := occurs (right_ne_zero_of_mul (right_ne_zero_of_mul ne))
    exact mem_range.2 (affine t mem ▸ bounded t)
  · exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_right_cancel e)
  · obtain ⟨t, mem, rfl⟩ := occurs (right_ne_zero_of_mul ne)
    exact ⟨δ t, mem_range.2 (by linarith [affine t mem, bounded t, Nat.le_mul_of_pos_left (δ t) pos]),
      by rwa [term, ← affine t mem], (affine t mem).symm⟩

end Filtration

variable {ι κ : Type} [Fintype ι] {g : ι → ℕ}

theorem degree_le (hg : ∀ i, g i ≤ 2) (T : ι → Bool) : degree g T ≤ Fintype.card ι * 2 :=
  (sum_le_card_nsmul _ _ 2 fun i _ => hg i).trans (Nat.mul_le_mul_right 2 (card_le_univ _))

variable [DecidableEq ι] [Fintype κ]

/-- The generating function of the graded pieces `β(r, r + m)`. No weight will exceed 2, so the sum covers all degrees. For
`m = 0` and a projection `A`, this is the score. -/
def pieceSeries (g : ι → ℕ) (m : ℕ) (q : ℝ) (A : MonomialMatrix ι κ K) : Quantity ι := fun S =>
  ∑ r ∈ range (Fintype.card ι * 2 + 1), q ^ r * piece g r (r + m) A S

variable {A B Q Q' : MonomialMatrix ι κ K} {S : Set (ι → Bool)} {r s D : ℕ}

theorem minor_part (C H : Set (ι → Bool)) : minor S (part A C H) = part (minor S A) C H := by
  simp only [minor, block_block, Set.inter_comm]

theorem rankOn_corner_eq_zero (h : ∀ t' t, A t' t ≠ 0 → degree g t.1 ≤ r → degree g t'.1 < s) :
    rankOn (corner g r s A) S = 0 :=
  Nat.cast_eq_zero.2 <| rank_eq_zero_iff.2 <| Matrix.ext fun t' t => by_contra fun ne =>
    have ⟨row, column, ne⟩ := block_ne_zero.1 (block_ne_zero.1 ne).2.2
    (h t' t ne column).not_ge row

/-- A corner of a band of width `D` is a sum of `D` graded pieces. -/
theorem sum_piece (band : ∀ t' t, A t' t ≠ 0 → degree g t'.1 ≤ degree g t.1 + D) (r : ℕ) :
    ∑ m ∈ range D, piece g r (r + (m + 1)) A S = rankOn (corner g r (r + 1) A) S :=
  (sum_range_sub' (fun m => rankOn (corner g r (r + (m + 1)) A) S) D).trans
    (sub_eq_self.2 (rankOn_corner_eq_zero fun t' t ne _ => by linarith [band t' t ne]))

theorem spaceW_mul (hS : S.OrdConnected) (hA : Triangular A) (hB : Triangular B) (I : Set (ι → Bool)) :
    spaceW (A * B) S I = (spaceW B S I).map (minor S A).mulVecLin := by
  rw [spaceW, minor_mul hS hA hB, columnSpan, mulVecLin_mul, Submodule.map_comp]
  rfl

variable [DecidableEq κ]

/-- Equation (11.4). A projection is the identity on its image, so a corner is the difference between a dimension that
depends only on the kernel and one that depends only on the image. -/
theorem rankOn_corner (hS : S.OrdConnected) (hA : Triangular A) (idempotent : A * A = A) (le : s ≤ r + 1) :
    rankOn (corner g r s A) S =
      dim (spaceW A S {T | degree g T ≤ r}) - below (spaceW A S Set.univ) (degree g ·.1) s := by
  rw [rankOn, minor_part, rank_block, below,
    show (Prod.fst ⁻¹' {T | s ≤ degree g T} : Set (Monomial ι κ))ᶜ = {t | degree g t.1 < s} from Set.ext fun _ => Nat.not_le]
  refine congrArg (_ - dim ·) (le_antisymm (inf_le_inf_right _ (spaceW_mono (Set.subset_univ _))) ?_)
  rintro _ ⟨⟨v, -, rfl⟩, low⟩
  have subset : {t : Monomial ι κ | degree g t.1 < s} ⊆ Prod.fst ⁻¹' {T | degree g T ≤ r} :=
    fun _ lt => Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt le)
  refine ⟨⟨(minor S A).mulVecLin v, spanSubset_mono subset low, ?_⟩, low⟩
  simp only [mulVecLin_apply, mulVec_mulVec, ← minor_mul hS hA hA, idempotent]

theorem score_eq (hS : S.OrdConnected) (hA : Triangular A) (idempotent : A * A = A) (g : ι → ℕ) (q : ℝ) :
    pieceSeries g 0 q A S = ∑ r ∈ range (Fintype.card ι * 2 + 1),
      q ^ r * (below (spaceW A S Set.univ) (degree g ·.1) (r + 1) - below (spaceW A S Set.univ) (degree g ·.1) r) :=
  sum_congr rfl fun r _ => by
    rw [piece, add_zero, rankOn_corner hS hA idempotent (Nat.le_succ _), rankOn_corner hS hA idempotent le_rfl,
      sub_sub_sub_cancel_left]

/-- At `q = 1` the score is the rank. -/
theorem score_one (hS : S.OrdConnected) (hA : Triangular A) (idempotent : A * A = A) (hg : ∀ i, g i ≤ 2) :
    pieceSeries g 0 1 A S = rankOn A S := by
  simp only [score_eq hS hA idempotent, one_pow, one_mul]
  rw [sum_range_sub (below _ _), below_zero, sub_zero, ← dim_spaceW_univ]
  exact congrArg dim <| inf_eq_left.2 fun _ _ =>
    Pi.mem_spanSubset_iff.2 fun t high => (high (Nat.lt_succ_of_le (degree_le hg t.1))).elim

/-- Multiplying the weights of the free variables by `γ` raises `q` to the power `γ`. The contracted variables add a constant
to all degrees. -/
theorem score_dilate (hA : Triangular A) (idempotent : A * A = A) {g' : ι → ℕ} (hg' : ∀ i, g' i ≤ 2) {γ : ℕ} (pos : 0 < γ)
    {ρ : Restriction ι} (dilated : ∀ i, ρ i = none → g' i = γ * g i) (q : ℝ) : pieceSeries g' 0 q A (subcube ρ) =
      q ^ degree g' (contracted ρ) * pieceSeries (fun i => if ρ i = none then g i else 0) 0 (q ^ γ) A (subcube ρ) := by
  simp only [score_eq (ordConnected_subcube ρ) hA idempotent]
  refine sum_below_affine (S := Prod.fst ⁻¹' subcube ρ) (columnSpan_le_spanSubset fun _ _ ne _ => (block_ne_zero.1 ne).1) pos
    (fun t mem => ?_) (fun t => Nat.lt_succ_of_le (degree_le hg' t.1)) q
  simp only [degree, sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have inside := mem i
  rcases state : ρ i with _ | _ | _
  · simp [contracted, state, dilated i state]
  all_goals simp [state] at inside; simp [contracted, state, inside]

/-- **Lemma 11.6.** The product `Q Q'` is a projection with the image of `Q` and the kernel of `Q'`, and links the two
scores. -/
theorem score_sub_score (hS : S.OrdConnected) (hg : ∀ i, g i ≤ 2) (hQ : Triangular Q) (hQ' : Triangular Q')
    (idempotent : Q * Q = Q) (idempotent' : Q' * Q' = Q') (square : (Q - Q') * (Q - Q') = 0)
    (band : ∀ t' t, Q' t' t ≠ 0 → degree g t'.1 ≤ degree g t.1 + D)
    (band' : ∀ t' t, (Q * Q') t' t ≠ 0 → degree g t'.1 ≤ degree g t.1 + D) (q : ℝ) :
    pieceSeries g 0 q Q S - pieceSeries g 0 q Q' S =
      (1 - q) * ∑ m ∈ range D, (pieceSeries g (m + 1) q Q' S - pieceSeries g (m + 1) q (Q * Q') S) := by
  have absorb {Q Q' : MonomialMatrix ι κ K} (idempotent : Q * Q = Q) (idempotent' : Q' * Q' = Q')
      (square : (Q - Q') * (Q - Q') = 0) : Q * Q' * Q = Q := by
    have := congrArg (Q * ·) square
    simp only [mul_sub, sub_mul, idempotent, idempotent', mul_zero] at this
    simp only [← mul_assoc, idempotent, sub_self, sub_zero] at this
    exact (sub_eq_zero.1 this).symm
  have left := absorb idempotent idempotent' square
  have right := absorb idempotent' idempotent (by rwa [← neg_sub, neg_mul_neg])
  have product := triangular_mul hQ hQ'
  have image : spaceW (Q * Q') S Set.univ = spaceW Q S Set.univ := by
    have le {A B : MonomialMatrix ι κ K} (hA : Triangular A) (hB : Triangular B) :
        spaceW (A * B) S Set.univ ≤ spaceW A S Set.univ :=
      (spaceW_mul hS hA hB _).trans_le (Submodule.map_mono fun _ _ => by simp [Pi.mem_spanSubset_iff])
    exact (le hQ hQ').antisymm (by simpa only [left] using le product hQ)
  have kernel (I : Set (ι → Bool)) : dim (spaceW (Q * Q') S I) = dim (spaceW Q' S I) := by
    have le {A B : MonomialMatrix ι κ K} (hA : Triangular A) (hB : Triangular B) :
        dim (spaceW (A * B) S I) ≤ dim (spaceW B S I) := by
      rw [spaceW_mul hS hA hB, dim_map]
      exact sub_le_self _ (dim_nonneg _)
    exact (le hQ hQ').antisymm (by simpa only [← mul_assoc, right] using le hQ' product)
  -- The Hilbert functions of the two images differ by two corners.
  let h (r : ℕ) := below (spaceW Q S Set.univ) (degree g ·.1) r - below (spaceW Q' S Set.univ) (degree g ·.1) r
  have corners (r : ℕ) : h (r + 1) = rankOn (corner g r (r + 1) Q') S - rankOn (corner g r (r + 1) (Q * Q')) S := by
    rw [rankOn_corner hS hQ' idempotent' le_rfl, rankOn_corner hS product (by rw [← mul_assoc, left]) le_rfl, image, kernel,
      sub_sub_sub_cancel_left]
  have by_parts (N : ℕ) :
      ∑ r ∈ range N, q ^ r * (h (r + 1) - h r) = (1 - q) * ∑ r ∈ range N, q ^ r * h (r + 1) + q ^ N * h N := by
    induction N with
    | zero => simp [h]
    | succ N ih => rw [sum_range_succ, sum_range_succ, ih]; ring
  have top (A : MonomialMatrix ι κ K) : rankOn (corner g (Fintype.card ι * 2) (Fintype.card ι * 2 + 1) A) S = 0 :=
    rankOn_corner_eq_zero fun t' _ _ _ => Nat.lt_succ_of_le (degree_le hg t'.1)
  calc _ = ∑ r ∈ range (Fintype.card ι * 2 + 1), q ^ r * (h (r + 1) - h r) := by
        rw [score_eq hS hQ idempotent, score_eq hS hQ' idempotent', ← sum_sub_distrib]
        exact sum_congr rfl fun r _ => by simp only [h]; ring
    _ = (1 - q) * ∑ r ∈ range (Fintype.card ι * 2 + 1), q ^ r * h (r + 1) := by
        rw [by_parts, corners, top, top, sub_self, mul_zero, add_zero]
    _ = _ := by
        simp only [pieceSeries, ← sum_sub_distrib, ← mul_sub]
        rw [sum_comm]
        simp only [← mul_sum, sum_sub_distrib, sum_piece band, sum_piece band', corners]

end Forrelation.Projections
