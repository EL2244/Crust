import Mathlib

/-! # Sunflowers, and the progress of sparsification

A formula is here a set of clauses, and a clause is a set of literals. A *sunflower* consists of the clauses of one size
that contain a given *heart*; what they have beyond it are its *petals*. Every solution satisfies the heart or else all
the petals. The algorithm of Impagliazzo, Paturi and Zane therefore picks a large sunflower and branches: it adds the
heart as a new clause, or it adds the petals. A new clause replaces the clauses that contain it.

To measure progress we give an added clause of `c` literals the weight `1 / A ^ c`. The added clauses never form a
sunflower of more than twice the size at which we branch. So their total weight is small, and new clauses weigh at least
twice as much as the added clauses that they replace. -/

noncomputable section
namespace ArbitraryGates.Sparsification
open Finset
variable {Λ ι : Type} {k p p' h : ℕ} {A : ℝ} {F N added : Finset (Finset Λ)} {C D H H' : Finset Λ}

/-- Short clauses are heavy. -/
def weight (A : ℝ) (F : Finset (Finset Λ)) : ℝ := ∑ C ∈ F, 1 / A ^ C.card

theorem weight_of_size (size : ∀ C ∈ F, C.card = h) : weight A F = F.card / A ^ h := by
  rw [weight, sum_congr rfl fun C hC => by rw [size C hC], sum_const, nsmul_eq_mul, mul_one_div]

variable [DecidableEq Λ]

theorem weight_le_sum (pos : 0 < A) (I : Finset ι) (part : ι → Finset (Finset Λ))
    (covers : ∀ C ∈ F, ∃ i ∈ I, C ∈ part i) : weight A F ≤ ∑ i ∈ I, weight A (part i) := by
  have nonneg (c : ℕ) : 0 ≤ 1 / A ^ c := by positivity
  calc weight A F ≤ ∑ C ∈ F, ∑ i ∈ I, if C ∈ part i then 1 / A ^ C.card else 0 := sum_le_sum fun C hC => by
        obtain ⟨i, hi, mem⟩ := covers C hC
        rw [← sum_filter]
        exact single_le_sum (f := fun _ => 1 / A ^ C.card) (fun _ _ => nonneg _) (mem_filter.2 ⟨hi, mem⟩)
    _ ≤ _ := sum_comm.trans_le <| sum_le_sum fun i _ => by
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun C hC => (mem_filter.1 hC).2) fun _ _ _ => nonneg _

/-! ## Sunflowers -/

/-- The clauses that consist of the heart `H` and `p` further literals. -/
def sunflower (F : Finset (Finset Λ)) (H : Finset Λ) (p : ℕ) : Finset (Finset Λ) :=
  F.filter fun C => H ⊆ C ∧ C.card = H.card + p

/-- What the clauses of a sunflower have beyond its heart. -/
def petals (F : Finset (Finset Λ)) (H : Finset Λ) (p : ℕ) : Finset (Finset Λ) := (sunflower F H p).image (· \ H)

/-- The sunflower has so many petals that we may branch on it. -/
def Large (k : ℕ) (A : ℝ) (F : Finset (Finset Λ)) (H : Finset Λ) (p : ℕ) : Prop :=
  H.Nonempty ∧ 0 < p ∧ A ^ p / (4 * k) < (sunflower F H p).card

/-- A `k`-CNF without the empty clause, in which no sunflower has more than twice the size at which we branch. -/
structure Sparse (k : ℕ) (A : ℝ) (F : Finset (Finset Λ)) : Prop where
  clauses : ∀ C ∈ F, C.Nonempty ∧ C.card ≤ k
  thin : ∀ H p, H.Nonempty → 0 < p → (sunflower F H p).card ≤ 2 * (A ^ p / (4 * k))

theorem mem_sunflower : C ∈ sunflower F H p ↔ C ∈ F ∧ H ⊆ C ∧ C.card = H.card + p := mem_filter

theorem card_petals : (petals F H p).card = (sunflower F H p).card :=
  card_image_of_injOn ((superset_injOn_sdiff H).mono fun _ hC => (mem_sunflower.1 hC).2.1)

theorem card_of_mem_petals (mem : D ∈ petals F H p) : D.card = p := by
  obtain ⟨C, hC, rfl⟩ := mem_image.1 mem
  obtain ⟨-, heart, size⟩ := mem_sunflower.1 hC
  rw [card_sdiff_of_subset heart]
  omega

/-- A sunflower among the petals comes from a sunflower with a larger heart. -/
theorem card_sunflower_petals : (sunflower (petals F H p) H' p').card ≤ (sunflower F (H ∪ H') p').card := by
  refine (card_le_card fun D hD => ?_).trans (card_image_le (f := (· \ H)))
  obtain ⟨petal, heart', size'⟩ := mem_sunflower.1 hD
  rw [card_of_mem_petals petal] at size'
  obtain ⟨C, hC, rfl⟩ := mem_image.1 petal
  obtain ⟨mem, heart, size⟩ := mem_sunflower.1 hC
  refine mem_image.2 ⟨C, mem_sunflower.2 ⟨mem, union_subset heart (heart'.trans sdiff_subset), ?_⟩, rfl⟩
  rw [card_union_of_disjoint (disjoint_right.2 fun l hl => (mem_sdiff.1 (heart' hl)).2)]
  omega

/-- In a sparse formula, the clauses that properly contain `H` have at most half the weight of `H`. -/
theorem Sparse.weight_above (S : Sparse k A F) (wide : 0 < k) (pos : 0 < A) (heart : H.Nonempty) :
    weight A {C ∈ F | H ⊂ C} ≤ 1 / A ^ H.card / 2 :=
  calc _ ≤ ∑ p ∈ range k, weight A (sunflower F H (p + 1)) := weight_le_sum pos _ _ fun C hC => by
        obtain ⟨mem, above⟩ := mem_filter.1 hC
        have longer := card_lt_card above
        have := (S.clauses C mem).2
        exact ⟨C.card - H.card - 1, mem_range.2 (by omega), mem_sunflower.2 ⟨mem, above.le, by omega⟩⟩
    _ ≤ ∑ _p ∈ range k, 1 / A ^ H.card / 2 / k := sum_le_sum fun p _ => by
        rw [weight_of_size fun C hC => (mem_sunflower.1 hC).2.2, div_le_iff₀ (pow_pos pos _)]
        refine (S.thin H (p + 1) heart p.succ_pos).trans_eq ?_
        generalize H.card = c
        field_simp
        ring
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 wide.ne')]

/-- So the whole formula has at most twice the weight of all unit clauses. -/
theorem Sparse.weight_le [Fintype Λ] (S : Sparse k A F) (wide : 0 < k) (pos : 0 < A) :
    weight A F ≤ Fintype.card Λ * (2 / A) :=
  calc weight A F ≤ ∑ l, weight A (insert {l} {C ∈ F | {l} ⊂ C}) :=
      weight_le_sum pos _ _ fun C hC => by
        obtain ⟨l, hl⟩ := (S.clauses C hC).1
        exact ⟨l, mem_univ l, mem_insert.2 ((singleton_subset_iff.2 hl).eq_or_lt'.imp_right (mem_filter.2 ⟨hC, ·⟩))⟩
    _ ≤ ∑ _l : Λ, 2 / A := sum_le_sum fun l _ => by
        have above := S.weight_above wide pos (singleton_nonempty l)
        rw [weight, sum_insert fun mem => (mem_filter.1 mem).2.false, ← weight, div_eq_mul_one_div 2]
        rw [card_singleton, pow_one] at above ⊢
        linarith [one_div_pos.2 pos]
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- In particular it has a linear number of clauses. -/
theorem Sparse.card_le [Fintype Λ] (S : Sparse k A F) (wide : 0 < k) (large : 1 ≤ A) :
    F.card ≤ Fintype.card Λ * (2 / A) * A ^ k := by
  have pos : 0 < A := by linarith
  refine (div_le_iff₀ (pow_pos pos k)).1 (le_trans ?_ (S.weight_le wide pos))
  rw [← mul_one_div, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun C hC => one_div_le_one_div_of_le (pow_pos pos _) (pow_le_pow_right₀ large (S.clauses C hC).2)

/-! ## One step of the algorithm -/

/-- The new clauses `N` replace the clauses that contain them. -/
def strengthen (N F : Finset (Finset Λ)) : Finset (Finset Λ) := N ∪ F.filter fun C => ∀ D ∈ N, ¬D ⊆ C

theorem mem_strengthen : C ∈ strengthen N F ↔ C ∈ N ∨ C ∈ F ∧ ∀ D ∈ N, ¬D ⊆ C := by
  rw [strengthen, mem_union, mem_filter]

/-- What the algorithm may add to `F`: parts of its clauses, all of one size `h` at which there is no large
sunflower. -/
structure Step (k : ℕ) (A : ℝ) (F N : Finset (Finset Λ)) (h : ℕ) : Prop where
  pos : 0 < h
  size : ∀ D ∈ N, D.card = h
  shortens : ∀ D ∈ N, ∃ C ∈ F, D ⊆ C ∧ h < C.card
  thin : ∀ H p, H.card + p = h → ¬Large k A F H p ∧ ¬Large k A N H p

/-- Among the large sunflowers take one with the shortest clauses, and among these one with the shortest petals. Then
its heart may be added, and so may its petals. -/
theorem Large.exists_steps (given : Large k A F H p) (wide : 0 < k) (hA : 4 * k ≤ A) :
    ∃ H p, Large k A F H p ∧ Step k A F {H} H.card ∧ Step k A F (petals F H p) p := by
  obtain ⟨H, p, large, least⟩ : ∃ H p, Large k A F H p ∧
      ∀ H' p', Large k A F H' p' → ¬(H'.card + p' < H.card + p ∨ H'.card + p' = H.card + p ∧ p' < p) := by
    obtain ⟨s, least⟩ := exists_minimalFor_of_wellFoundedLT (fun s : Finset Λ × ℕ => Large k A F s.1 s.2)
      (fun s => toLex (s.1.card + s.2, s.2)) ⟨(H, p), given⟩
    exact ⟨s.1, s.2, least.prop, fun H' p' large lt => least.not_lt (j := (H', p')) large (Prod.Lex.lt_iff.2 lt)⟩
  have several {F H p} (large : Large k A F H p) : 1 < (sunflower (Λ := Λ) F H p).card := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.2 wide
    have threshold : 4 * k ≤ A ^ p := hA.trans (le_self_pow₀ (by linarith) large.2.1.ne')
    exact Nat.one_lt_cast.1 (((one_le_div (by linarith)).2 threshold).trans_lt large.2.2)
  have heart := card_pos.2 large.1
  have petal := large.2.1
  refine ⟨H, p, large, ⟨heart, by simp, fun D hD => ?_, fun H' p' size => ⟨(least H' p' · (by omega)), ?_⟩⟩,
    petal, fun _ => card_of_mem_petals, fun D hD => ?_, fun H' p' size => ⟨(least H' p' · (by omega)), ?_⟩⟩
  · obtain ⟨C, hC⟩ := card_pos.1 (Nat.zero_lt_of_lt (several large))
    obtain ⟨mem, above, size⟩ := mem_sunflower.1 hC
    exact ⟨C, mem, mem_singleton.1 hD ▸ above, by omega⟩
  · exact fun large' => (several large').not_ge ((card_filter_le _ _).trans (card_singleton H).le)
  · obtain ⟨C, hC, rfl⟩ := mem_image.1 hD
    obtain ⟨mem, -, size⟩ := mem_sunflower.1 hC
    exact ⟨C, mem, sdiff_subset, by omega⟩
  · -- A large sunflower among the petals would give one in `F` with shorter petals.
    intro large'
    have := card_union_le H H'
    have := card_pos.2 large'.1
    exact least (H ∪ H') p'
      ⟨large.1.mono subset_union_left, large'.2.1, large'.2.2.trans_le (Nat.cast_le.2 card_sunflower_petals)⟩
      (by omega)

/-! ## The invariant -/

/-- A formula on the way, together with those of its clauses that the algorithm has added. -/
structure Stage (k : ℕ) (A : ℝ) (F added : Finset (Finset Λ)) : Prop where
  clauses : ∀ C ∈ F, C.Nonempty ∧ C.card ≤ k
  subset : added ⊆ F
  sparse : Sparse k A added
  /-- An added clause has replaced all clauses that properly contain it. -/
  replaces : ∀ D ∈ added, ∀ C ∈ F, D ⊆ C → C.card ≤ D.card

/-- A step keeps the invariant. The new clauses form no large sunflower, and neither do the old ones of their size. -/
theorem Stage.next (S : Stage k A F added) (step : Step k A F N h) :
    Stage k A (strengthen N F) (strengthen N added) := by
  have clauses (C) (hC : C ∈ strengthen N F) : C.Nonempty ∧ C.card ≤ k := by
    rcases mem_strengthen.1 hC with new | old
    · obtain ⟨C', hC', -, longer⟩ := step.shortens C new
      rw [← card_pos, step.size C new]
      exact ⟨step.pos, longer.le.trans (S.clauses C' hC').2⟩
    · exact S.clauses C old.1
  have subset : strengthen N added ⊆ strengthen N F := fun C hC =>
    mem_strengthen.2 ((mem_strengthen.1 hC).imp_right fun old => ⟨S.subset old.1, old.2⟩)
  refine ⟨clauses, subset, ⟨fun C hC => clauses C (subset hC), fun H p heart petal => ?_⟩, fun D hD C hC above => ?_⟩
  · by_cases size : H.card + p = h
    · have both : sunflower (strengthen N added) H p ⊆ sunflower N H p ∪ sunflower F H p := fun C => by
        simp only [mem_union, mem_sunflower, mem_strengthen]
        exact fun hC => hC.1.imp (⟨·, hC.2⟩) fun old => ⟨S.subset old.1, hC.2⟩
      have count := (Nat.cast_le (α := ℝ)).2 ((card_le_card both).trans (card_union_le _ _))
      have thin := step.thin H p size
      simp only [Large, heart, petal, true_and, not_lt, Nat.cast_add] at thin count
      linarith [thin.1, thin.2]
    · refine le_trans (Nat.cast_le.2 (card_le_card fun C hC => ?_)) (S.sparse.thin H p heart petal)
      obtain ⟨mem, shape⟩ := mem_sunflower.1 hC
      have old : C ∉ N := fun new => size (shape.2.symm.trans (step.size C new))
      exact mem_sunflower.2 ⟨((mem_strengthen.1 mem).resolve_left old).1, shape⟩
  · rcases mem_strengthen.1 hD with hD | hD <;> rcases mem_strengthen.1 hC with hC | hC
    · rw [step.size D hD, step.size C hC]
    · exact absurd above (hC.2 D hD)
    · obtain ⟨C', hC', above', -⟩ := step.shortens C hC
      exact (card_le_card above').trans (S.replaces D hD.1 C' hC' (above.trans above'))
    · exact S.replaces D hD.1 C hC.1 above

/-- **Progress.** At least half of the weight of the new clauses is a net gain. -/
theorem Stage.progress (S : Stage k A F added) (step : Step k A F N h) (wide : 0 < k) (pos : 0 < A) :
    weight A added + weight A N / 2 ≤ weight A (strengthen N added) := by
  have replaced : weight A (added.filter fun C => ¬∀ D ∈ N, ¬D ⊆ C) ≤ weight A N / 2 := by
    refine (weight_le_sum pos N (fun D => {C ∈ added | D ⊂ C}) fun C hC => ?_).trans ?_
    · obtain ⟨mem, D, hD, above⟩ : C ∈ added ∧ ∃ D ∈ N, D ⊆ C := by simpa using hC
      obtain ⟨C', hC', above', longer⟩ := step.shortens D hD
      refine ⟨D, hD, mem_filter.2 ⟨mem, above.lt_of_ne fun same => ?_⟩⟩
      exact (step.size D hD ▸ S.replaces D (same ▸ mem) C' hC' above').not_gt longer
    · rw [weight, sum_div]
      exact sum_le_sum fun D hD => S.sparse.weight_above wide pos (card_pos.1 (step.size D hD ▸ step.pos))
  have before := sum_filter_add_sum_filter_not added (fun C => ∀ D ∈ N, ¬D ⊆ C) fun C => 1 / A ^ C.card
  have fresh : Disjoint N (added.filter fun C => ∀ D ∈ N, ¬D ⊆ C) :=
    disjoint_left.2 fun D hD kept => (mem_filter.1 kept).2 D hD subset_rfl
  unfold weight strengthen at *
  rw [sum_union fresh]
  linarith

end ArbitraryGates.Sparsification
