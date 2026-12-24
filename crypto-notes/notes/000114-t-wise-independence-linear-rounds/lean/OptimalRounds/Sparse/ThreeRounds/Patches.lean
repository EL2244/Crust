import OptimalRounds.Sparse.ThreeRounds.Balls

/-!
# Patches (Step 1 of Lemma 12.7)

We cover the block with patches of constant size, one around each input column, so that two patches that meet at all
have a large overlap. To do so we first partition the columns into large clusters, around the points of a net. The patch
of a column then consists of the clusters of that column and its neighbours.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Finset ColumnGraph

variable {Pos : Type} [Fintype Pos] [DecidableEq Pos] {m a Γ : ℕ} {H : ColumnGraph Pos m a}

/-- A patch of words around each input column. It contains the adjacent columns and lies within distance `r`. Two
patches are disjoint or share at least `σ` words. -/
structure Patches (H : ColumnGraph Pos m a) (σ r : ℕ) where
  patch : Fin m → Finset Pos
  covers : ∀ c, H.words (H.ball 1 c) ⊆ patch c
  within : ∀ c, patch c ⊆ H.words (H.ball r c)
  overlap : ∀ c c', ¬Disjoint (patch c) (patch c') → σ ≤ #(patch c ∩ patch c')

theorem Patches.disjoint {σ r : ℕ} (P : Patches H σ r) {c c' : Fin m} (far : c' ∉ H.ball (2 * r) c) :
    Disjoint (P.patch c) (P.patch c') :=
  (disjoint_words (disjoint_ball far)).mono (P.within c) (P.within c')

omit [DecidableEq Pos] in
/-- Each column can be assigned to a centre within distance `2 n`, so that every centre receives its ball of radius
`n`. -/
theorem exists_clusters [NeZero a] (H : ColumnGraph Pos m a) (n : ℕ) :
    ∃ centre : Fin m → Fin m, (∀ c, centre c ∈ H.ball (n + n) c) ∧
      ∀ c, ∀ c' ∈ H.ball n (centre c), centre c' = centre c := by
  obtain ⟨net, -, apart, dense⟩ := H.exists_net (n + n) univ
  have nearest (c : Fin m) : ∃ z ∈ net, z ∈ H.ball (n + n) c ∧ ∀ z' ∈ net, c ∈ H.ball n z' → z = z' := by
    by_cases close : ∃ z ∈ net, c ∈ H.ball n z
    · obtain ⟨z, hz, near⟩ := close
      exact ⟨z, hz, ball_mono (by omega) (ball_symm near), fun z' hz' near' =>
        apart z hz z' hz' (ball_trans near (ball_symm near'))⟩
    · obtain ⟨z, hz, near⟩ := dense c (mem_univ c)
      exact ⟨z, hz, near, fun z' hz' near' => (close ⟨z', hz', near'⟩).elim⟩
  choose centre mem near unique using nearest
  exact ⟨centre, near, fun c c' => unique c' _ (mem c)⟩

/-- In a large, locally sparse graph, the overlaps can be exponentially large in the radius of the patches. -/
theorem exists_patches (sparse : H.LocalSparsity Γ) (ha : 4 ≤ a) {n : ℕ} (large : Γ * (2 * (a ^ 2) ^ n) ≤ m) :
    Nonempty (Patches H (4 ^ n) (4 * n + 1)) := by
  have : NeZero a := ⟨by omega⟩
  obtain ⟨centre, near, receives⟩ := exists_clusters H n
  refine ⟨fun c => H.words {c' | ∃ d ∈ H.ball 1 c, centre d = centre c'}, fun c => words_mono fun d hd => ?_,
    fun c => words_mono fun c' hc' => ?_, fun c c' meet => ?_⟩
  · exact mem_filter.2 ⟨mem_univ d, d, hd, rfl⟩
  · obtain ⟨d, hd, same⟩ := (mem_filter.1 hc').2
    exact ball_mono (by omega)
      (ball_trans (ball_trans hd (near d)) (same ▸ ball_symm (near c') : c' ∈ H.ball (n + n) _))
  · obtain ⟨i, hi, hi'⟩ := not_disjoint_iff.1 meet
    calc 4 ^ n ≤ #(H.ball n (centre (H.input i))) := sparse.le_card_ball ha large
      _ ≤ #(H.words (H.ball n (centre (H.input i)))) := card_words (H := H) ▸ Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := card_le_card fun j hj => by
        simp only [mem_inter, mem_words, mem_filter, mem_univ, true_and, receives _ _ (mem_words.1 hj)] at hi hi' ⊢
        exact ⟨hi, hi'⟩

end OptimalRounds.Sparse
