import SearchToDecision.Counting.Families

/-!
# Lists of four indices

The fourth moment of the count is a sum over lists of four indices. As for a sum of independent variables, the lists that matter
are those in which every column occurs at least twice. Nearly all of these split into two pairs of indices that are far apart.
See part (f) of the proof of Lemma 11.12.
-/

noncomputable section
namespace SearchToDecision
open Index
open Fintype (card)

variable {F E ι : Type} [Field F] [Fintype E] [DecidableEq ι] {n d : ℕ} {B : Finset ι}

/-- Some column is used by only one index of the list. -/
def HasUnrepeated (π : Fin n → Index F E ι) : Prop := ∃ j i, ∀ j' ≠ j, (π j i).1 ∉ (π j').columns

theorem exists_repetition {π : Fin n → Index F E ι} (repeated : ¬HasUnrepeated π) {j : Fin n} {c : ι} (hc : c ∈ (π j).columns) :
    ∃ j' ≠ j, c ∈ (π j').columns := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
  by_contra! nowhere
  exact repeated ⟨j, i, nowhere⟩

/-- Double counting: every column lies in at least two indices, and every index has at most `card E` columns. -/
theorem two_mul_card_listColumns_le {π : Fin n → Index F E ι} (repeated : ¬HasUnrepeated π) :
    2 * (listColumns π).card ≤ n * card E := by
  suffices (listColumns π).card * 2 ≤ card (Fin n) * card E by rwa [mul_comm, Fintype.card_fin] at this
  refine Finset.card_mul_le_card_mul (fun c j => c ∈ (π j).columns) (fun c hc => ?_) fun j _ => ?_
  · obtain ⟨j, used⟩ := mem_listColumns.1 hc
    obtain ⟨j', ne, again⟩ := exists_repetition repeated used
    exact Finset.one_lt_card.2 ⟨j', by simpa using again, j, by simpa using used, ne⟩
  · exact (Finset.card_le_card fun _ hc => (Finset.mem_filter.1 hc).2).trans (π j).card_columns_le

theorem Index.Far.symm {ν ν' : Index F E ι} (valid : ν.Valid B) (valid' : ν'.Valid B) (far : Far d ν ν') : Far d ν' ν :=
  le_of_le_of_eq far (Finset.card_sdiff_comm (valid'.card_columns.trans valid.card_columns.symm))

/-- If one index is near two others, these three use few columns, and the fourth only repeats them. -/
theorem card_listColumns_le_of_near {π : Fin 4 → Index F E ι} (repeated : ¬HasUnrepeated π) {a b c : Fin 4} (last : Fin 4)
    (all : ∀ j ≠ last, j = a ∨ j = b ∨ j = c) (near : ¬Far d (π a) (π b)) (near' : ¬Far d (π a) (π c)) :
    (listColumns π).card ≤ card E + 2 * d := by
  have covered : listColumns π ⊆ (π a).columns ∪ (π b).columns \ (π a).columns ∪ (π c).columns \ (π a).columns := fun x hx => by
    obtain ⟨j, used⟩ := mem_listColumns.1 hx
    obtain ⟨j', ne, again⟩ := exists_repetition repeated used
    -- One of the two indices that use `x` is not the last.
    have := all j
    have := all j'
    grind
  grw [covered, Finset.card_union_le, Finset.card_union_le, card_columns_le]
  unfold Far at near near'
  omega

theorem far_pairs_or_few_columns (d : ℕ) {π : Fin 4 → Index F E ι} (valid : ∀ j, (π j).Valid B) (repeated : ¬HasUnrepeated π) :
    Far d (π 0) (π 1) ∧ Far d (π 2) (π 3) ∨ Far d (π 0) (π 2) ∧ Far d (π 1) (π 3) ∨ (listColumns π).card ≤ card E + 2 * d := by
  have flip {a b : Fin 4} (near : ¬Far d (π a) (π b)) : ¬Far d (π b) (π a) := fun far => near (far.symm (valid b) (valid a))
  refine or_iff_not_imp_left.2 fun first => or_iff_not_imp_left.2 fun second => ?_
  rcases not_and_or.1 first with near | near <;> rcases not_and_or.1 second with near' | near'
  · exact card_listColumns_le_of_near repeated 3 (by decide) near near'
  · exact card_listColumns_le_of_near repeated 2 (by decide) (flip near) near'
  · exact card_listColumns_le_of_near repeated 1 (by decide) near (flip near')
  · exact card_listColumns_le_of_near repeated 0 (by decide) (flip near) (flip near')

/-- A random list is unlikely to use `x` fewer columns than it could. -/
theorem pr_few_columns_le [Fintype F] [Fintype ι] [Nonempty ι] {v x : ℕ} (fewer : v + x ≤ card E * n) :
    ℙ[π : Fin n → Index F E ι, (listColumns π).card ≤ v] ≤ (v : ℝ) ^ (card E * n) / (card ι : ℝ) ^ x := by
  have one_le : (1 : ℝ) ≤ card ι := Nat.one_le_cast.2 Fintype.card_pos
  have listed {U : Finset ι} (few : U.card ≤ v) : ∃ w : Fin v → ι, U ⊆ Finset.univ.image w :=
    ⟨fun t => if h : t.1 < U.card then (U.equivFin.symm ⟨t, h⟩).1 else Classical.arbitrary ι, fun c hc =>
      Finset.mem_image.2 ⟨(U.equivFin ⟨c, hc⟩).castLE few, Finset.mem_univ _, by simp⟩⟩
  have each (w : Fin v → ι) :
      ℙ[π : Fin n → Index F E ι, ∀ j i, (π j i).1 ∈ Finset.univ.image w] ≤ (v / card ι : ℝ) ^ (card E * n) := by
    rw [pr_unif_forall fun ν : Index F E ι => ∀ i, (ν i).1 ∈ Finset.univ.image w,
      pr_unif_forall fun x : ι × Fˣ => x.1 ∈ Finset.univ.image w, pr_column_mem, Fintype.card_fin, pow_mul]
    grw [Finset.card_image_le, Finset.card_fin]
  calc ℙ[π : Fin n → Index F E ι, (listColumns π).card ≤ v]
      ≤ ℙ[π : Fin n → Index F E ι, ∃ w : Fin v → ι, ∀ j i, (π j i).1 ∈ Finset.univ.image w] :=
        Law.pr_mono _ fun π few => (listed few).imp fun w sub j i => sub (mem_listColumns.2 ⟨j, (π j).mem_columns i⟩)
    _ ≤ (card ι : ℝ) ^ v * (v ^ (card E * n) / (card ι : ℝ) ^ (card E * n)) :=
        (Law.pr_exists_le_card_mul_const _ each).trans_eq (by simp [div_pow])
    _ ≤ (card ι : ℝ) ^ v * (v ^ (card E * n) / (card ι : ℝ) ^ (v + x)) := by gcongr
    _ = (v : ℝ) ^ (card E * n) / (card ι : ℝ) ^ x := by rw [pow_add]; field_simp

end SearchToDecision
