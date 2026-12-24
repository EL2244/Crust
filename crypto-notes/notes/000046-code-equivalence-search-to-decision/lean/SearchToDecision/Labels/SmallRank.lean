import SearchToDecision.Labels.RandomEquations

/-!
# Rigidity: row operations of small rank

Suppose that a row operation `S` of small rank `r ≥ 1` has the effect of a sparse column operation `Z`. If `Z` has `2r`
independent columns, the generator matrix maps these sparse vectors into a space of dimension `r`. If it does not, `r`
independent codewords lie in the span of `2r` sparse vectors, up to sparse errors. Both are unlikely. This is the last paragraph
of the proof of Lemma 8.1.
-/

noncomputable section
namespace SearchToDecision
open Matrix
open Fintype (card)

variable {F ρ ι : Type} [Field F] [Fintype ρ] [Fintype ι]

/-- A matrix of rank `s` is spanned by `s` of its rows. -/
theorem exists_spanning_rows {Z : Matrix ρ ι F} {s : ℕ} (rank : Z.rank = s) :
    ∃ (f : Fin s → ρ) (C : Matrix ρ (Fin s) F), Z = C * Z.submatrix f id := by
  obtain ⟨f, hf⟩ := exists_rows_rank_eq rank.ge
  refine ⟨f, ker_mulVecLin_le_iff.1 (Submodule.eq_of_le_of_finrank_eq (fun v (zero : Z *ᵥ v = 0) => ?_) ?_).ge⟩
  · exact show Z.submatrix f id *ᵥ v = 0 from funext fun i => congrFun zero (f i)
  · rw [finrank_ker_mulVecLin, finrank_ker_mulVecLin, hf, rank]

variable [Fintype F]

/-- A random matrix is unlikely to map `2r` given independent vectors into a space of dimension `r`. -/
theorem pr_collapses_le {r : ℕ} (V : Matrix (Fin (2 * r)) ι F) :
    ℙ[Y : Matrix ρ ι F, Vᵀ.rank = 2 * r ∧ (Y * Vᵀ).rank ≤ r] ≤ (card F : ℝ) ^ ((2 : ℕ) + -((card ρ - r) * r : ℕ) : ℤ) := by
  by_cases full : Vᵀ.rank = 2 * r
  · obtain ⟨N, hN⟩ := rank_eq_card_width_iff_exists_left_inverse.1 (full.trans (Fintype.card_fin _).symm)
    have uniform : (law fun Y : Matrix ρ ι F => Y * Vᵀ) = unif _ :=
      law_of_surjective (AddMonoidHom.mk' (fun Y : Matrix ρ ι F => Y * Vᵀ) fun _ _ => Matrix.add_mul ..) fun R =>
        ⟨R * N, show R * N * Vᵀ = R by rw [Matrix.mul_assoc, hN, Matrix.mul_one]⟩
    calc ℙ[Y : Matrix ρ ι F, Vᵀ.rank = 2 * r ∧ (Y * Vᵀ).rank ≤ r]
        ≤ ℙ[A : Matrix ρ (Fin (2 * r)) F, A.rank ≤ r] :=
          (Law.pr_mono _ fun _ h => h.2).trans_eq (pr_unif_comp uniform fun A => A.rank ≤ r)
      _ ≤ 4 / (card F : ℝ) ^ ((card ρ - r) * r) :=
          (pr_rank_le r).trans_eq (by rw [Fintype.card_fin, show 2 * r - r = r by omega])
      _ ≤ card F ^ 2 / (card F : ℝ) ^ ((card ρ - r) * r) := by gcongr; nlinarith only [two_le_card_field (F := F)]
      _ = _ := by rw [card_zpow_add, _root_.zpow_neg, zpow_natCast, div_eq_mul_inv]
  · rw [Law.pr_eq_zero _ fun _ h => full h.1]
    positivity

variable [DecidableEq F] [DecidableEq ι] {g m r s : ℕ}

theorem pr_small_rank_many_columns (few : lowWeightCount F ι g ≤ card F ^ m) (pos : 1 ≤ r) (small : r + 3 * m + 2 ≤ card ρ) :
    ℙ[Y : Matrix ρ ι F, ∃ S Z, SparseAction g Y S Z ∧ S.rank = r ∧ 2 * r ≤ Z.rank] ≤ (card F : ℝ) ^ (-m : ℤ) := by
  refine le_trans (Law.pr_mono _ ?_)
    ((pr_exists_sparse_le few fun V : Matrix (Fin (2 * r)) ι F => pr_collapses_le (ρ := ρ) V).trans (card_zpow_mono ?_))
  · rintro Y ⟨S, Z, action, rfl, many⟩
    obtain ⟨c, independent⟩ := exists_cols_rank_eq many
    obtain ⟨drop, -, same⟩ := action.same_effect
    refine ⟨(Z.submatrix id c)ᵀ, fun i => action.columns (c i), independent, (rank_submatrix_le (Y * Z) id c).trans ?_⟩
    rw [← same, Matrix.mul_assoc, ← Matrix.mul_sub]
    exact rank_mul_le_left _ _
  · have room : (3 * m + 2) * r ≤ (card ρ - r) * r := Nat.mul_le_mul_right r (by omega)
    have total : m * (2 * r) + 2 + m ≤ (3 * m + 2) * r := by nlinarith only [pos, Nat.zero_le m]
    rw [Fintype.card_fin]
    omega

theorem pr_small_rank_few_rows (few : lowWeightCount F ι g ≤ card F ^ m) (pos : 1 ≤ r) (le : s ≤ 2 * r)
    (small : card ρ + 2 * r + 4 * m ≤ card ι) :
    ℙ[Y : Matrix ρ ι F, ∃ S Z, SparseAction g Y S Z ∧ S.rank = r ∧ Z.rank = s] ≤ (card F : ℝ) ^ (-m : ℤ) := by
  classical
  have union := pr_exists_matrix_le fun U : Matrix (Fin r) ρ F => pr_exists_matrix_le fun C : Matrix (Fin r) (Fin s) F =>
    pr_exists_sparse_le few fun V : Matrix (Fin s) ι F => pr_exists_sparse_le few fun R : Matrix (Fin r) ι F =>
      pr_rows_eq_le U (C * V + R)
  refine le_trans (Law.pr_mono _ ?_) (union.trans (card_zpow_mono ?_))
  · rintro Y ⟨S, Z, action, rank_S, rank_Z⟩
    obtain ⟨f, independent⟩ := exists_rows_rank_eq rank_S.ge
    obtain ⟨f', C, span⟩ := exists_spanning_rows rank_Z
    let X : Matrix (Fin r) ρ F := (1 : Matrix ρ ρ F).submatrix f id
    have select : X * S = S.submatrix f id := congrArg (Matrix.submatrix · f id) (Matrix.one_mul S)
    obtain ⟨R, sparse, words⟩ := action.on_words X
    refine ⟨X * S, X * Y * C, Z.submatrix f' id, fun i => action.rows (f' i), R, sparse, ?_, ?_⟩
    · rw [select, independent, Fintype.card_fin]
    · rw [Matrix.mul_assoc (X * Y), ← span, words]
  · have room := Nat.mul_le_mul_left r small
    have total : r * card ρ + r * s + m * s + m * r + m ≤ r * card ι := by
      linarith [Nat.mul_le_mul_left r le, Nat.mul_le_mul_left m le, Nat.mul_le_mul_left m pos]
    simp only [Fintype.card_fin]
    omega

/-- With high probability, no row operation of small nonzero rank acts sparsely. -/
theorem pr_small_rank (few : lowWeightCount F ι g ≤ card F ^ m) {t : ℕ} (dimension : 2 * t + 3 * m + 2 ≤ card ρ)
    (redundancy : card ρ + 4 * t + 4 * m ≤ card ι) :
    ℙ[Y : Matrix ρ ι F, ∃ S Z, SparseAction g Y S Z ∧ S ≠ 0 ∧ S.rank ≤ 2 * t] ≤ (card ι + 1) ^ 2 * (card F : ℝ) ^ (-m : ℤ) := by
  have given_ranks (x : Fin (2 * t) × Fin (card ι + 1)) :
      ℙ[Y : Matrix ρ ι F, ∃ S Z, SparseAction g Y S Z ∧ S.rank = x.1.val + 1 ∧ Z.rank = x.2.val] ≤ (card F : ℝ) ^ (-m : ℤ) := by
    have := x.1.2
    rcases le_total x.2.val (2 * (x.1.val + 1)) with le | ge
    · exact pr_small_rank_few_rows few (by omega) le (by omega)
    · refine le_trans (Law.pr_mono _ ?_) (pr_small_rank_many_columns (ρ := ρ) (r := x.1.val + 1) few (by omega) (by omega))
      rintro Y ⟨S, Z, action, rank_S, rank_Z⟩
      exact ⟨S, Z, action, rank_S, rank_Z ▸ ge⟩
  refine le_trans (Law.pr_mono _ ?_) ((Law.pr_exists_le_card_mul_const _ given_ranks).trans ?_)
  · rintro Y ⟨S, Z, action, nonzero, small⟩
    have := rank_pos_iff.2 nonzero
    exact ⟨(⟨S.rank - 1, by omega⟩, ⟨Z.rank, Nat.lt_succ_of_le Z.rank_le_card_width⟩), S, Z, action,
      (Nat.sub_add_cancel this).symm, rfl⟩
  · grw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, show 2 * t ≤ card ι + 1 by omega]
    simp [sq]

end SearchToDecision
