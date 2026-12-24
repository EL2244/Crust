import LargeCoefficients.Adversary.SpreadRows
/-!
# The shifting lemma (Lemma 4.2)

This is the pigeonhole argument, and the only step that uses small coefficients. If `a` takes few values, then for nearly
every row the potentials of any set of remembered vertices can be lowered together without lowering `a`.
-/
noncomputable section
namespace LargeCoefficients
open Finset
variable {V J : Type} [DecidableEq V] {M : ℕ}

/-- `x'` is `x` with `t` subtracted from the potentials on `C`. -/
def Lowered (C : Finset V) (t : ℕ) (x x' : V → J × Fin M) : Prop :=
  ∀ u, (x' u).1 = (x u).1 ∧ (x' u).2.val + (if u ∈ C then t else 0) = (x u).2.val

/-- `x` has the property `P`, and loses it under every shift of `C`. -/
def Lowest (P : (V → J × Fin M) → Prop) (C : Finset V) (x : V → J × Fin M) : Prop :=
  P x ∧ ∀ t x', 0 < t → Lowered C t x x' → ¬P x'

/-- Any row can be shifted until some potential on `C` is 0. -/
theorem exists_lowered_to_zero [NeZero M] {C : Finset V} (hC : C.Nonempty) (x : V → J × Fin M) :
    ∃ t x', Lowered C t x x' ∧ ∃ u ∈ C, (x' u).2 = 0 := by
  obtain ⟨u, hu, least⟩ := C.exists_min_image (fun u => (x u).2.val) hC
  refine ⟨(x u).2, fun v => ((x v).1, ⟨(x v).2 - if v ∈ C then (x u).2.val else 0, by omega⟩), fun v => ⟨rfl, ?_⟩,
    u, hu, by simp [hu]⟩
  grind

variable [Fintype J]

/-- The row `x` has at most `w` vertices to remember, such that any set of them can be shifted down and still attain
`a x`. For the empty set this says that the remembered part of `x` itself attains `a x`. -/
def Shiftable (X : Set (V → J × Fin M)) (a : (V → J × Fin M) → ℝ) (w : ℕ) (x : V → J × Fin M) : Prop :=
  ∃ I, #I ≤ w ∧ ∀ C ⊆ I, ∃ t x', 0 < t ∧ Lowered C t x x' ∧ Attains X a (a x) I x'

variable [Fintype V] [Nonempty J] [NeZero M]

/-- Whatever the property, few rows are lowest: among the shifts of a row at most one is lowest, and in one of them a
potential on `C` is 0. -/
theorem pr_lowest_le (P : (V → J × Fin M) → Prop) (C : Finset V) : (unif _).pr (Lowest P C) ≤ #C * (1 / M : ℝ) := by
  classical
  obtain rfl | hC := C.eq_empty_or_nonempty
  · rw [Law.pr_eq_zero _ fun x (h : Lowest P ∅ x) => h.2 1 x one_pos (by simp [Lowered]) h.1]
    simp
  choose t bottom lowered zero using exists_lowered_to_zero (J := J) (M := M) hC
  have same_shift {x x'} (hx : Lowest P C x) (hx' : Lowest P C x') (h : bottom x = bottom x') : t x ≤ t x' := by
    by_contra lt
    refine hx.2 (t x - t x') x' (by omega) (fun u => ?_) hx'.1
    have := lowered x u
    have := lowered x' u
    grind
  calc _ ≤ (unif (V → J × Fin M)).pr fun x => ∃ u ∈ C, (x u).2 = 0 := by
        rw [pr_unif, pr_unif]
        refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
        refine card_le_card_of_injOn bottom (fun x _ => by simpa using zero x) fun x hx x' hx' h => funext fun u => ?_
        have hx := (mem_filter.1 hx).2
        have hx' := (mem_filter.1 hx').2
        have first := lowered x u
        rw [h, (same_shift hx hx' h).antisymm (same_shift hx' hx h.symm)] at first
        exact Prod.ext (first.1.symm.trans (lowered x' u).1) (Fin.ext (first.2.symm.trans (lowered x' u).2))
    _ ≤ _ := Law.pr_exists_mem_le_card_mul _ C fun u _ => by
        rw [pr_unif_comp (law_apply (K := fun _ => J × Fin M) u) (·.2 = 0), pr_unif_snd (· = 0), pr_unif_eq,
          Fintype.card_fin]

/-- Few rows are lowest for some value `r`, some set `I` of at most `w` vertices and some `C ⊆ I`. -/
theorem pr_exists_lowest_le (P : ℝ → Finset V → (V → J × Fin M) → Prop) (values : Finset ℝ) (w : ℕ) :
    ((unif _).pr fun x => ∃ r ∈ values, ∃ I ∈ smallSets V w, ∃ C ∈ I.powerset, Lowest (P r I) C x) ≤
      #values * ((2 * Fintype.card V + 1) ^ w * (w * (1 / M : ℝ))) := by
  refine Law.pr_exists_mem_le_card_mul _ _ fun r _ => (Law.pr_exists_mem_le _ _ _).trans ?_
  calc _ ≤ ∑ I ∈ smallSets V w, #I.powerset * (w * (1 / M : ℝ)) :=
        sum_le_sum fun I hI => Law.pr_exists_mem_le_card_mul _ _ fun C hC => (pr_lowest_le _ C).trans <| by
          have := (card_le_card (mem_powerset.1 hC)).trans (mem_smallSets.1 hI)
          gcongr
    _ ≤ _ := by
      simp only [← sum_mul, card_powerset]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast sum_smallSets_le (V := V) 2 w) (by positivity)

/-- **Lemma 4.2.** If `a` takes at most `M / (w (4N + 2)ʷ)` values, then all rows of `X` outside a set of measure `2¹⁻ʷ` are
shiftable. -/
theorem shifting_lemma (X : Set (V → J × Fin M)) (a : (V → J × Fin M) → ℝ) (w : ℕ)
    (few : (Set.range a).ncard * (w * (4 * Fintype.card V + 2) ^ w : ℝ) ≤ M) :
    ((unif _).pr fun x => x ∈ X ∧ ¬Shiftable X a w x) ≤ 2 * (1 / 2) ^ w := by
  rw [Set.ncard_eq_toFinset_card _ (Set.finite_range a)] at few
  rw [two_mul]
  refine le_trans (Law.pr_le_add _ fun x ⟨hx, stuck⟩ => ?cover) (add_le_add (spread_rows X a w)
    ((pr_exists_lowest_le (Attains X a) (Set.finite_range a).toFinset w).trans ?count))
  case cover =>
    -- A stuck row is an exception to Lemma 4.1, or lowest among the rows that attain its value.
    by_cases h : ∃ I, #I ≤ w ∧ Attains X a (a x) I x
    · obtain ⟨I, small, attains⟩ := h
      simp only [Shiftable, not_exists, not_and, not_forall] at stuck
      obtain ⟨C, hC, lowest⟩ := stuck I small
      exact .inr ⟨a x, (Set.Finite.mem_toFinset _).2 ⟨x, rfl⟩, I, mem_smallSets.2 small, C, mem_powerset.2 hC,
        attains, lowest⟩
    · exact .inl ⟨hx, h⟩
  case count =>
    have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
    calc _ = #(Set.finite_range a).toFinset * (w * (4 * Fintype.card V + 2) ^ w : ℝ) / M * (1 / 2) ^ w := by
          rw [show (2 * Fintype.card V + 1 : ℝ) = (4 * Fintype.card V + 2) * (1 / 2) by ring, mul_pow]
          ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hM).2 few)

end LargeCoefficients
