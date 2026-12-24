import CircularFlows.Definitions

/-! # Packing bases

Edmonds' theorem on disjoint bases, which for the edges of a graph is the theorem of Nash-Williams and Tutte. The proof is that
of Rado's theorem: offer every vector to every basis, and withdraw offers for as long as the necessary condition holds. -/

noncomputable section

namespace CircularFlows
open Finset Module Submodule

variable {ι κ : Type} [DecidableEq ι]

/-- The set function `r` is monotone and submodular. -/
def IsRankFunction (r : Finset ι → ℕ) : Prop := ∀ X Y U I, U ⊆ X ∪ Y → I ⊆ X ∩ Y → r U + r I ≤ r X + r Y

section Submodular
variable [Fintype ι] {r : Finset ι → ℕ} {m N : ℕ}

/-- There are `m` disjoint sets of total rank at least `N`, unless some set `S` obviously prevents it. -/
theorem IsRankFunction.exists_disjoint (hr : IsRankFunction r) (h : ∀ S, N ≤ #Sᶜ + m * r S) :
    ∃ A : Fin m → Finset ι, N ≤ ∑ t, r (A t) ∧ ∀ e i j, e ∈ A i → e ∈ A j → i = j := by
  obtain ⟨A, good, least⟩ := Set.exists_min_image {A : Fin m → Finset ι | ∀ S, N ≤ #Sᶜ + ∑ t, r (A t ∩ S)}
    (fun A => ∑ t, #(A t)) (Set.toFinite _) ⟨fun _ => univ, by simpa using h⟩
  refine ⟨A, by simpa using good univ, fun e i j hi hj => by_contra fun ne => ?_⟩
  -- Some set prevents us from withdrawing `e` from `A i`, and another from `A j`.
  let without (i t : Fin m) : Finset ι := {x ∈ A t | ¬(t = i ∧ x = e)}
  have obstacle (i) (hi : e ∈ A i) : ∃ S, e ∈ S ∧ #Sᶜ + ∑ t, r (without i t ∩ S) < N := by
    by_contra! none
    refine (least (without i) fun S => ?_).not_gt
      (sum_lt_sum (fun t _ => card_filter_le _ _) ⟨i, mem_univ _, card_lt_card (filter_ssubset.2 ⟨e, hi, by simp⟩)⟩)
    by_cases he : e ∈ S
    · exact none S he
    · have same (t) : without i t ∩ S = A t ∩ S := by
        ext x; by_cases hx : x = e <;> simp [without, hx, he]
      simpa only [same] using good S
  obtain ⟨X, hX, lowX⟩ := obstacle i hi
  obtain ⟨Y, hY, lowY⟩ := obstacle j hj
  -- Then their union, or their intersection without `e`, was an obstacle already.
  have ranks : ∑ t, (r (A t ∩ (X ∪ Y)) + r (A t ∩ (X ∩ Y).erase e)) ≤ ∑ t, (r (without i t ∩ X) + r (without j t ∩ Y)) := by
    refine sum_le_sum fun t _ => hr _ _ _ _ (fun x => ?_) (fun x => ?_) <;>
      simp only [without, mem_inter, mem_union, mem_filter, mem_erase] <;> clear * - ne hX hY <;> grind
  have sizes : #(X ∪ Y)ᶜ + #((X ∩ Y).erase e)ᶜ = #Xᶜ + #Yᶜ + 1 := by
    rw [compl_erase, card_insert_of_notMem (by simp [hX, hY]), Finset.compl_union, Finset.compl_inter,
      ← add_assoc, card_inter_add_card_union]
  rw [sum_add_distrib, sum_add_distrib] at ranks
  have := good (X ∪ Y)
  have := good ((X ∩ Y).erase e)
  omega

/-- The same when the element `e` may be used `μ e` times. We replace it by that many parallel copies. -/
theorem IsRankFunction.exists_packing (hr : IsRankFunction r) {μ : ι → ℕ} (h : ∀ S, N ≤ ∑ e ∈ Sᶜ, μ e + m * r S) :
    ∃ A : Fin m → Finset ι, N ≤ ∑ t, r (A t) ∧ ∀ e, #{t | e ∈ A t} ≤ μ e := by
  have copies : IsRankFunction fun S : Finset (Σ e, Fin (μ e)) => r (S.image Sigma.fst) := fun X Y U I hU hI =>
    hr _ _ _ _ (by rw [← image_union]; exact image_subset_image hU)
      ((image_subset_image hI).trans (image_inter_subset _ _ _))
  obtain ⟨A, large, disjoint⟩ := copies.exists_disjoint (m := m) (N := N) fun S => by
    refine (h (S.image Sigma.fst)).trans (Nat.add_le_add_right ?_ _)
    calc _ = #((S.image Sigma.fst)ᶜ.sigma fun e => (univ : Finset (Fin (μ e)))) := by simp [card_sigma]
      _ ≤ _ := card_le_card fun x hx => mem_compl.2 fun hS => mem_compl.1 (mem_sigma.1 hx).1 (mem_image_of_mem _ hS)
  refine ⟨fun t => (A t).image Sigma.fst, large, fun e => ?_⟩
  calc _ ≤ #(univ.biUnion fun j : Fin (μ e) => {t | ⟨e, j⟩ ∈ A t}) := card_le_card fun t ht => by
        obtain ⟨⟨_, j⟩, mem, rfl⟩ := mem_image.1 (mem_filter.1 ht).2
        exact mem_biUnion.2 ⟨j, mem_univ _, by simpa using mem⟩
    _ ≤ ∑ _ : Fin (μ e), 1 := card_biUnion_le.trans (sum_le_sum fun j _ =>
        card_le_one.2 fun t ht t' ht' => disjoint _ t t' (mem_filter.1 ht).2 (mem_filter.1 ht').2)
    _ = μ e := by simp

end Submodular

/-- The space spanned by the vectors with indices in `S`. -/
def spanOf (b : ι → κ → ℤ) (S : Finset ι) : Submodule ℝ (κ → ℝ) := span ℝ (toReal ∘ b '' S)

variable {b : ι → κ → ℤ} {S T : Finset ι}

section
omit [DecidableEq ι]

theorem mem_spanOf {i : ι} (h : i ∈ S) : toReal (b i) ∈ spanOf b S := subset_span ⟨i, h, rfl⟩

theorem spanOf_le {W : Submodule ℝ (κ → ℝ)} (h : ∀ i ∈ S, toReal (b i) ∈ W) : spanOf b S ≤ W :=
  span_le.2 (Set.image_subset_iff.2 h)

theorem exists_isBasis_subset (h : spanOf b S = ⊤) : ∃ T ⊆ S, IsBasis b T := by
  obtain ⟨T, subset, -, spans, independent⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty ℝ (toReal ∘ b)) (Set.empty_subset S)
  lift T to Finset ι using S.finite_toSet.subset subset
  exact ⟨T, subset, independent, top_unique (h ▸ span_le.2 spans)⟩

theorem isBasis_iff_card [Fintype κ] : IsBasis b T ↔ LinearIndepOn ℝ (toReal ∘ b) T ∧ #T = Fintype.card κ := by
  refine and_congr_right fun independent => ?_
  have rank : finrank ℝ (spanOf b T) = #T := by
    rw [spanOf, Set.image_eq_range, finrank_span_eq_card independent]
    simp
  rw [← rank, ← finrank_fintype_fun_eq_card ℝ]
  exact eq_top_iff_finrank_eq

theorem isBasis_iff_spanOf [Fintype κ] : IsBasis b T ↔ spanOf b T = ⊤ ∧ #T = Fintype.card κ := by
  refine ⟨fun h => ⟨h.2, (isBasis_iff_card.1 h).2⟩, fun ⟨spans, card⟩ => ⟨?_, spans⟩⟩
  rw [spanOf, Set.image_eq_range] at spans
  exact linearIndependent_of_top_le_span_of_card_eq_finrank spans.ge (by simpa)

end

variable [Fintype κ]

theorem isRankFunction_finrank (b : ι → κ → ℤ) : IsRankFunction fun S => finrank ℝ (spanOf b S) := by
  intro X Y U I hU hI
  refine le_trans (add_le_add (finrank_mono (spanOf_le fun i hi => ?_)) (finrank_mono (spanOf_le fun i hi => ?_)))
    (finrank_sup_add_finrank_inf_eq (spanOf b X) (spanOf b Y)).le
  · exact (mem_union.1 (hU hi)).elim (fun h => mem_sup_left (mem_spanOf h)) fun h => mem_sup_right (mem_spanOf h)
  · exact ⟨mem_spanOf (mem_inter.1 (hI hi)).1, mem_spanOf (mem_inter.1 (hI hi)).2⟩

variable [Fintype ι]

/-- The partition inequalities for general vectors: the lengths outside a set make up for the dimensions that it misses. -/
def RankInequalities (b : ι → κ → ℤ) (s : ι → ℝ) : Prop :=
  ∀ S, (Fintype.card κ : ℝ) ≤ ∑ i ∈ Sᶜ, s i + finrank ℝ (spanOf b S)

/-- **Base packing.** There are `m` bases that use the vector `i` at most `μ i` times, for any integers `μ i ≥ m * s i`. -/
theorem RankInequalities.exists_bases {s : ι → ℝ} (h : RankInequalities b s) (m : ℕ) (μ : ι → ℕ)
    (hμ : ∀ i, m * s i ≤ μ i) : ∃ T : Fin m → Finset ι, (∀ t, IsBasis b (T t)) ∧ ∀ i, #{t | i ∈ T t} ≤ μ i := by
  obtain ⟨A, large, few⟩ := (isRankFunction_finrank b).exists_packing (m := m) (N := m * Fintype.card κ) (μ := μ) fun S => by
    have scaled := mul_le_mul_of_nonneg_left (h S) m.cast_nonneg
    rw [mul_add, mul_sum] at scaled
    exact_mod_cast scaled.trans (add_le_add (sum_le_sum fun i _ => hμ i) le_rfl)
  -- The total rank is as large as it can be, so each of the sets spans.
  have spans (t) : spanOf b (A t) = ⊤ := by
    refine eq_top_of_finrank_eq ((finrank_le _).eq_of_not_lt fun lt => large.not_gt ?_)
    simpa using sum_lt_sum (fun t _ => finrank_le (spanOf b (A t))) ⟨t, mem_univ t, lt⟩
  choose T subset basis using fun t => exists_isBasis_subset (spans t)
  exact ⟨T, basis, fun i => (card_le_card fun t => by simpa using @subset t i).trans (few i)⟩

end CircularFlows
