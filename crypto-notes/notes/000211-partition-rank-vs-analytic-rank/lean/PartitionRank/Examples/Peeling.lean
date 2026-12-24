import PartitionRank.Statements
import PartitionRank.Forms.Products
import Shared.LinearAlgebra.RankBlocks
import Shared.LinearAlgebra.RankNormalForm

/-!
# Peeling a matrix (Section 2.1)

The special case that shows the strategy: peel off `r` rows and `r` columns, and repeat on a corner of half the rank.
The paper counts the roots of a minor with their multiplicities. Here they appear as the eigenvalues of a Schur
complement. Nothing in the proof of the main theorem depends on this file.
-/

namespace PartitionRank

open Finset Matrix Module

variable {K ρ σ : Type} [Field K] [Fintype ρ] [Fintype σ] [DecidableEq ρ] [DecidableEq σ]

/-- Each dimension of an eigenspace takes up a root of the characteristic polynomial. -/
theorem sum_finrank_eigenspace_le {M : Type} [AddCommGroup M] [Module K M] [Module.Finite K M] (φ : End K M)
    (Γ : Finset K) : ∑ t ∈ Γ, finrank K (φ.eigenspace t) ≤ finrank K M := by
  classical
  calc _ ≤ ∑ t ∈ Γ, φ.charpoly.roots.count t := sum_le_sum fun t _ => by simpa using φ.finrank_eigenspace_le t
    _ ≤ ∑ t ∈ Γ ∪ φ.charpoly.roots.toFinset, φ.charpoly.roots.count t := sum_le_sum_of_subset subset_union_left
    _ = φ.charpoly.roots.card := Multiset.sum_count_eq_card fun t h => mem_union_right _ (Multiset.mem_toFinset.2 h)
    _ ≤ _ := φ.charpoly.card_roots'.trans_eq φ.charpoly_natDegree

omit [DecidableEq ρ] [DecidableEq σ] in
/-- **Not much of the rank can stay hidden.** Let `P A = 0` and `A Q = 0`, so that `P B Q` is the corner of `B` that is
left when the rows and columns of `A` are peeled off. If the rank does not rise above that of `A` at `q` points
`B - t A` of the line, then this corner has rank at most `rank A / q`. -/
theorem card_mul_rank_corner_le {A B : Matrix ρ σ K} {P : Matrix ρ ρ K} {Q : Matrix σ σ K} (hP : P * A = 0)
    (hQ : A * Q = 0) (Γ : Finset K) (line : ∀ t ∈ Γ, (B - t • A).rank ≤ A.rank) :
    Γ.card * (P * B * Q).rank ≤ A.rank := by
  generalize hr : A.rank = r at *
  generalize hm : (P * B * Q).rank = m
  obtain ⟨X, Y, block⟩ := card_le_rank_iff_exists_mul_mul_eq_one.1 ((Fintype.card_fin r).trans_le hr.ge)
  obtain ⟨X', Y', corner⟩ := card_le_rank_iff_exists_mul_mul_eq_one.1 ((Fintype.card_fin m).trans_le hm.ge)
  let S := X * B * Y - X * B * (Q * Y') * (X' * P * B * Y)
  have hidden (t) (ht : t ∈ Γ) : m ≤ finrank K (End.eigenspace S.toLin' t) := by
    rw [End.eigenspace_def, show S.toLin' - t • 1 = (S - t • 1).toLin' by simp [End.one_eq_id]]
    have left : X' * P * A = 0 := by rw [Matrix.mul_assoc, hP, Matrix.mul_zero]
    have right : X * A * (Q * Y') = 0 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hQ]; simp
    have one : X' * P * B * (Q * Y') = 1 := by simpa only [Matrix.mul_assoc] using corner
    have minor : fromRows X (X' * P) * (B - t • A) * fromCols Y (Q * Y') =
        fromBlocks (X * B * Y - t • 1) (X * B * (Q * Y')) (X' * P * B * Y) 1 := by
      rw [fromRows_mul, fromRows_mul_fromCols]
      simp [Matrix.mul_sub, Matrix.sub_mul, left, right, one, block]
    have bound := (minor ▸ rank_mul_mul_le _ (B - t • A) _).trans (line t ht)
    rw [rank_fromBlocks_of_isUnit₂₂ _ _ _ (by simp), inv_one, Matrix.mul_one, sub_right_comm, Fintype.card_fin] at bound
    have nullity := (rank_add_finrank_ker (S - t • 1)).trans (Fintype.card_fin _)
    exact Nat.le_of_add_le_add_right (bound.trans_eq (nullity.symm.trans (add_comm ..)))
  exact (card_nsmul_le_sum _ _ _ hidden).trans ((sum_finrank_eigenspace_le _ Γ).trans_eq (finrank_fin_fun K))

/-- Peeling round after round. Multiplying by `1 - P` removes `rank P` rows, and multiplying by `1 - Q` removes
`rank Q` columns. Nothing is left after `r + r/2 + … ≤ 2r` of each. -/
theorem exists_cover {Y : Type} [AddCommGroup Y] [Module K Y] (r : ℕ) (L : Y →ₗ[K] Matrix ρ σ K)
    (small : ∀ y, (L y).rank ≤ r) :
    ∃ (P : Matrix ρ ρ K) (Q : Matrix σ σ K), P.rank ≤ 2 * r ∧ Q.rank ≤ 2 * r ∧ ∀ y, (1 - P) * L y * (1 - Q) = 0 := by
  classical
  induction r using Nat.strong_induction_on generalizing L with | _ r ih =>
  obtain rfl | pos := r.eq_zero_or_pos
  · exact ⟨0, 0, by simp, by simp, fun y => by simp [rank_eq_zero_iff.1 (Nat.le_zero.1 (small y))]⟩
  by_cases never : ∀ y, (L y).rank ≠ r
  · obtain ⟨P, Q, hP, hQ, zero⟩ := ih (r - 1) (by omega) L fun y => Nat.le_sub_one_of_lt ((small y).lt_of_ne (never y))
    exact ⟨P, Q, by omega, by omega, zero⟩
  obtain ⟨y₀, largest⟩ := not_forall_not.1 never
  obtain ⟨G, hG⟩ := exists_mul_mul_eq_self (L y₀)
  let corner : Y →ₗ[K] Matrix ρ σ K := IsLinearMap.mk' (fun y => (1 - L y₀ * G) * L y * (1 - G * L y₀))
    ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩
  have halved (y) : (corner y).rank ≤ r / 2 := by
    have := card_mul_rank_corner_le (A := L y₀) (B := L y) (P := 1 - L y₀ * G) (Q := 1 - G * L y₀)
      (by simp [Matrix.sub_mul, hG]) (by simp [Matrix.mul_sub, ← Matrix.mul_assoc, hG]) {0, 1}
      fun t _ => by simpa [largest] using small (y - t • y₀)
    rw [card_pair zero_ne_one, largest, mul_comm] at this
    exact (Nat.le_div_iff_mul_le two_pos).2 this
  obtain ⟨P, Q, hP, hQ, zero⟩ := ih (r / 2) (by omega) corner halved
  refine ⟨L y₀ * G + P * (1 - L y₀ * G), G * L y₀ + (1 - G * L y₀) * Q, ?_, ?_, fun y => ?_⟩
  · exact (rank_add_le ..).trans ((add_le_add (rank_mul_le_left ..) (rank_mul_le_left ..)).trans (by omega))
  · exact (rank_add_le ..).trans ((add_le_add (rank_mul_le_right ..) (rank_mul_le_right ..)).trans (by omega))
  · rw [← sub_sub, ← sub_sub, ← one_sub_mul, ← mul_one_sub]
    simpa only [corner, IsLinearMap.mk'_apply, Matrix.mul_assoc] using zero y

omit [DecidableEq ρ] [DecidableEq σ] in
/-- Pairing two multilinear maps in complementary arguments through a matrix of rank `r` gives `r` products. -/
theorem isSumOfProducts_pairing {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] {S T : Finset ι} {a : (∀ i, V i) → ρ → K} {b : (∀ i, V i) → σ → K} (M : Matrix ρ σ K)
    (ha : IsMultilinearIn K S a) (hb : IsMultilinearIn K T b) (split : S.Nonempty ∧ T.Nonempty ∧ T = Sᶜ) :
    IsSumOfProducts (fun x => a x ⬝ᵥ M *ᵥ b x) M.rank := by
  obtain ⟨hS, hT, rfl⟩ := split
  obtain ⟨U, W, factor⟩ := rank_le_iff_exists_mul.1 (le_refl M.rank)
  refine ⟨fun j x => (Uᵀ *ᵥ a x) j * (W *ᵥ b x) j, fun j => isProduct_iff.2 ?_, fun x => ?_⟩
  · exact ⟨S, _, _, hS, hT, ha.map (.proj j ∘ₗ Uᵀ.mulVecLin), hb.map (.proj j ∘ₗ W.mulVecLin), fun _ => rfl⟩
  · refine (congrArg (a x ⬝ᵥ · *ᵥ b x) factor).trans ?_
    simp only [← mulVec_mulVec, mulVec_transpose]
    exact dotProduct_mulVec ..

theorem peeling_a_matrix : PeelingAMatrix := by
  intro K _ n r L small
  obtain ⟨P, Q, hP, hQ, zero⟩ := exists_cover r L small
  have split (z y x) : z ⬝ᵥ L y *ᵥ x = z ⬝ᵥ P *ᵥ (L y *ᵥ x) + (z ᵥ* ((1 - P) * L y)) ⬝ᵥ Q *ᵥ x := by
    have := zero y
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at this
    rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ← this, ← dotProduct_add, ← add_mulVec]
    simp [Matrix.sub_mul]
  constructor
  · refine ⟨LinearMap.ker Pᵀ.mulVecLin, LinearMap.ker Q.mulVecLin, ?_, ?_, fun z hz y x hx => ?_⟩
    · rw [finrank_ker_mulVecLin, rank_transpose, Fintype.card_fin]; omega
    · rw [finrank_ker_mulVecLin, Fintype.card_fin]; omega
    · rw [split, dotProduct_mulVec, ← mulVec_transpose, show Pᵀ *ᵥ z = 0 from hz, show Q *ᵥ x = 0 from hx]
      simp
  · have argument (i) := IsMultilinearIn.argument (K := K) (V := fun i => Fin (n i) → K) i
    have right : IsMultilinearIn K ({1} ∪ {2}) fun x : ∀ i, Fin (n i) → K => L (x 1) *ᵥ x 2 :=
      .pi fun a => (((argument 1).map L).entry (W := Fin (n 2) → K) a).dot (argument 2) (by decide)
    have left : IsMultilinearIn K ({0} ∪ {1}) fun x : ∀ i, Fin (n i) → K => x 0 ᵥ* (1 - P) ᵥ* L (x 1) :=
      .pi fun b => ((argument 0).map (1 - P).vecMulLinear).dot (b := fun x a => L (x 1) a b)
        (.pi fun a => ((argument 1).map L).map (entryLinearMap K K a b)) (by decide)
    have rows := isSumOfProducts_pairing P (argument 0) right (by decide)
    have columns := isSumOfProducts_pairing Q left (argument 2) (by decide)
    refine ⟨P.rank + Q.rank, by omega, ?_⟩
    convert rows.add columns using 1
    exact funext fun x => (split ..).trans (by rw [← vecMul_vecMul]; rfl)

end PartitionRank
