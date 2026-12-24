import SearchToDecision.Labels.RandomEquations

/-!
# Rigidity: row operations that are far from scalar

Suppose that `S - c` has rank above `2t` for every scalar `c`. Then for at least half of the matrices `X` with `t` rows, the
rows of `X` and `X S` are independent. So we can fix `X`, and in the union bound we need only guess `X S` and not all of `S`.
This is the paragraph "Large rank" in the proof of Lemma 8.1.
-/

noncomputable section
namespace SearchToDecision
open Matrix
open Fintype (card)

variable {F ρ ι : Type} [Field F] [Fintype F] [Fintype ρ] [DecidableEq ρ] [Fintype ι] {t : ℕ}

/-- `S` differs from every scalar by a matrix of rank above `r`. -/
def FarFromScalar (r : ℕ) (S : Matrix ρ ρ F) : Prop := ∀ c : F, r < (S - c • 1).rank

omit [Fintype F] in
theorem FarFromScalar.rank_combination {r : ℕ} {S : Matrix ρ ρ F} (far : FarFromScalar r S) {a b : F} (nonzero : a ≠ 0 ∨ b ≠ 0) :
    r < (a • 1 + b • S).rank := by
  by_cases hb : b = 0
  · rw [hb, zero_smul, add_zero, rank_smul (nonzero.resolve_right (not_not.2 hb)), rank_one]
    exact (far 0).trans_le (rank_le_card_width _)
  · have : a • 1 + b • S = b • (S - (-a / b) • 1) := by match_scalars <;> field
    rw [this, rank_smul hb]
    exact far _

/-- A given relation between the rows of `X` and `X S` is unlikely, as we see by resampling one row of `X`. -/
theorem FarFromScalar.pr_relation_le {S : Matrix ρ ρ F} (far : FarFromScalar (2 * t) S) {v : Fin t ⊕ Fin t → F} (hv : v ≠ 0) :
    ℙ[X : Matrix (Fin t) ρ F, v ᵥ* fromRows X (X * S) = 0] ≤ 1 / (card F : ℝ) ^ (2 * t + 1) := by
  obtain ⟨i, nonzero⟩ : ∃ i, v (.inl i) ≠ 0 ∨ v (.inr i) ≠ 0 := by
    obtain ⟨i | i, hi⟩ := Function.ne_iff.1 hv
    exacts [⟨i, .inl hi⟩, ⟨i, .inr hi⟩]
  let relation (X : Matrix (Fin t) ρ F) := v ᵥ* fromRows X (X * S)
  have shifted (X) (u : ρ → F) :
      relation (X + vecMulVec (Pi.single i 1) u) = relation X + u ᵥ* (v (.inl i) • 1 + v (.inr i) • S) := by
    simp only [relation, vecMul_fromRows, Matrix.add_mul, vecMulVec_mul, vecMul_add, vecMul_vecMulVec, dotProduct_single,
      mul_one, Function.comp_apply, vecMul_smul, vecMul_one]
    abel
  calc ℙ[X, relation X = 0]
      = 𝔼 u : ρ → F, ℙ[X : Matrix (Fin t) ρ F, relation (X + vecMulVec (Pi.single i 1) u) = 0] := by
        simp only [pr_unif_comp (law_add_right _) (relation · = 0), Law.ex_const]
    _ = 𝔼 X : Matrix (Fin t) ρ F, ℙ[u : ρ → F, relation (X + vecMulVec (Pi.single i 1) u) = 0] := Law.ex_comm ..
    _ ≤ _ := Law.ex_le_const _ fun X => by
        simp only [shifted, add_eq_zero_iff_eq_neg']
        exact pr_vecMul_eq_le (far.rank_combination nonzero) _

theorem FarFromScalar.half_independent {S : Matrix ρ ρ F} (far : FarFromScalar (2 * t) S) :
    1 / 2 ≤ ℙ[X : Matrix (Fin t) ρ F, (fromRows X (X * S)).rank = card (Fin t ⊕ Fin t)] := by
  have each (v : Fin t ⊕ Fin t → F) :
      ℙ[X : Matrix (Fin t) ρ F, v ≠ 0 ∧ v ᵥ* fromRows X (X * S) = 0] ≤ 1 / (card F : ℝ) ^ (2 * t + 1) := by
    by_cases hv : v = 0
    · rw [Law.pr_eq_zero _ fun _ h => h.1 hv]
      positivity
    · exact (Law.pr_mono _ fun _ h => h.2).trans (far.pr_relation_le hv)
  have dependent : ℙ[X : Matrix (Fin t) ρ F, ¬(fromRows X (X * S)).rank = card (Fin t ⊕ Fin t)] ≤ 1 / 2 :=
    calc _ ≤ ℙ[X : Matrix (Fin t) ρ F, ∃ v ≠ 0, v ᵥ* fromRows X (X * S) = 0] :=
          Law.pr_mono _ fun X ne => rank_lt_card_height_iff.1 ((rank_le_card_height _).lt_of_ne ne)
      _ ≤ card (Fin t ⊕ Fin t → F) * (1 / (card F : ℝ) ^ (2 * t + 1)) := Law.pr_exists_le_card_mul_const _ each
      _ = 1 / card F := by rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Nat.cast_pow]; field
      _ ≤ 1 / 2 := by grw [← two_le_card_field]
  rw [Law.pr_not] at dependent
  linarith

omit [DecidableEq ρ] in
/-- If the rows of `X` and `W` are independent, then `W Y` is uniform even given `X Y`. -/
theorem pr_words_eq_le (X W : Matrix (Fin t) ρ F) (Z : Matrix ι ι F) (R : Matrix (Fin t) ι F) :
    ℙ[Y : Matrix ρ ι F, (fromRows X W).rank = card (Fin t ⊕ Fin t) ∧ W * Y - X * Y * Z = R] ≤
      (card F : ℝ) ^ (-(card (Fin t) * card ι : ℕ) : ℤ) := by
  by_cases full : (fromRows X W).rank = card (Fin t ⊕ Fin t)
  · obtain ⟨V, hV⟩ := rank_eq_card_height_iff_exists_right_inverse.1 full
    refine (Law.pr_mono _ fun _ h => h.2).trans_eq (pr_matrix_eq (fun Y => W * Y - X * Y * Z) (fun Y Y' => ?_) (fun R => ?_) R)
    · simp only [Matrix.mul_add, Matrix.add_mul]
      abel
    · have both : fromRows X W * (V * fromRows 0 R) = fromRows 0 R := by rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
      rw [fromRows_mul, fromRows_ext_iff] at both
      exact ⟨V * fromRows 0 R, by simp only [both.1, both.2, Matrix.zero_mul, sub_zero]⟩
  · rw [Law.pr_eq_zero _ fun _ h => full h.1]
    positivity

/-- With high probability, no row operation that is far from scalar acts sparsely. -/
theorem pr_large_rank [DecidableEq F] [DecidableEq ι] {g m : ℕ} (few : lowWeightCount F ι g ≤ card F ^ m)
    (room : t * card ρ + m * card ι + m * t + m ≤ t * card ι) :
    ℙ[Y : Matrix ρ ι F, ∃ S Z, SparseAction g Y S Z ∧ FarFromScalar (2 * t) S] ≤ 2 * (card F : ℝ) ^ (-m : ℤ) := by
  let Detects (X : Matrix (Fin t) ρ F) (Y : Matrix ρ ι F) := ∃ (W : Matrix (Fin t) ρ F) (Z : Matrix ι ι F), SparseRows g Z ∧
    ∃ R, SparseRows g R ∧ (fromRows X W).rank = card (Fin t ⊕ Fin t) ∧ W * Y - X * Y * Z = R
  have rare (X) : ℙ[Y, Detects X Y] ≤ (card F : ℝ) ^ (-m : ℤ) := by
    refine (pr_exists_matrix_le fun W => pr_exists_sparse_le few fun Z => pr_exists_sparse_le few fun R =>
      pr_words_eq_le X W Z R).trans (card_zpow_mono ?_)
    simp only [Fintype.card_fin]
    omega
  calc ℙ[Y : Matrix ρ ι F, ∃ S Z, SparseAction g Y S Z ∧ FarFromScalar (2 * t) S]
      ≤ ℙ[Y, 1 / 2 ≤ ℙ[X, Detects X Y]] := Law.pr_mono _ fun Y ⟨S, Z, action, far⟩ =>
        far.half_independent.trans <| Law.pr_mono _ fun X independent => by
          obtain ⟨R, sparse, words⟩ := action.on_words X
          exact ⟨X * S, Z, action.rows, R, sparse, independent, sub_eq_of_eq_add' words⟩
    _ ≤ (𝔼 Y, ℙ[X, Detects X Y]) / (1 / 2) := Law.pr_ge_le _ (fun _ => Law.pr_nonneg _ _) (by norm_num)
    _ ≤ 2 * (card F : ℝ) ^ (-m : ℤ) := by
        have swap : 𝔼 Y, ℙ[X, Detects X Y] = 𝔼 X, ℙ[Y, Detects X Y] := Law.ex_comm ..
        linarith [Law.ex_le_const (unif _) rare]

end SearchToDecision
