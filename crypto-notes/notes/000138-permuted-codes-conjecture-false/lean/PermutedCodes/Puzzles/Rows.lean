import PermutedCodes.Definitions

/-!
# From puzzle samples to rows (step 2 of Corollary 10.2)

A puzzle hides which labels belong to the same position. Once these classes of labels are known, we number the classes,
and the labels within each class, in a fixed order. That need not undo the secret permutation, but what is left of it is
only a shuffle of the positions and a relabeling at each position. A sample becomes a disguised word with some entries
missing.
-/

noncomputable section

namespace PermutedCodes.Puzzles

open Finset Equiv Function

/-- Distinct keys put a finite type in order: an element goes to the number of elements with smaller keys. -/
theorem exists_ranking {ι : Type} [Fintype ι] {n : ℕ} (card : Fintype.card ι = n) {key : ι → ℕ} (h : Injective key) :
    ∃ r : ι ≃ Fin n, ∀ i, (r i).1 = #{j | key j < key i} := by
  let r (i : ι) : Fin n := ⟨#{j | key j < key i}, card ▸ card_lt_univ_of_notMem (x := i) (by simp)⟩
  have mono {i j} (lt : key i < key j) : r i < r j :=
    card_lt_card ⟨monotone_filter_right _ fun _ _ h => h.trans lt, fun sub => by simpa using @sub i (by simpa using lt)⟩
  have inj : Injective r := fun i j eq =>
    h (le_antisymm (not_lt.1 fun lt => (mono lt).ne' eq) (not_lt.1 fun lt => (mono lt).ne eq))
  exact ⟨.ofBijective r ((Fintype.bijective_iff_injective_and_card r).2 ⟨inj, by simpa using card⟩), fun _ => rfl⟩

variable {K : Type} [Fintype K] {N w : ℕ}

/-- A fixed order on the labels. -/
def number (α : Fin N × K) : ℕ := finProdFinEquiv (α.1, Fintype.equivFin K α.2)

theorem number_injective : Injective (number (K := K) (N := N)) :=
  Fin.val_injective.comp (((Equiv.refl _).prodCongr (Fintype.equivFin K)).trans finProdFinEquiv).injective

/-- An assignment of a class of labels to each label. -/
abbrev Classes (K : Type) (N : ℕ) := Fin N × K → Finset (Fin N × K)

/-- The labels that `π` gives to the same position as `α`. -/
def trueClasses (π : Perm (Fin N × K)) : Classes K N := fun α => {α' | (π.symm α').1 = (π.symm α).1}

/-- The classes are numbered in the order of their last labels. -/
def columnOf (S : Classes K N) (α : Fin N × K) : ℕ :=
  #{n ∈ univ.image fun α' => (S α').sup number | n < (S α).sup number}

variable [DecidableEq K]

theorem trueClasses_apply (π : Perm (Fin N × K)) (i : Fin N) (a : K) :
    trueClasses π (π (i, a)) = univ.image fun b => π (i, b) := by
  ext α
  obtain ⟨⟨i', b⟩, rfl⟩ := π.surjective α
  simp [trueClasses, eq_comm]

/-- With the true classes, the columns are the positions in some other order. -/
theorem exists_shuffle (π : Perm (Fin N × K)) : ∃ σ : Perm (Fin N), ∀ i a, columnOf (trueClasses π) (π (i, a)) = σ i := by
  let last (i : Fin N) : ℕ := (univ.image fun b => π (i, b)).sup number
  by_cases empty : IsEmpty K
  · exact ⟨1, fun _ a => empty.elim a⟩
  rw [not_isEmpty_iff] at empty
  have attained (i) : ∃ b, last i = number (π (i, b)) := by
    obtain ⟨_, mem, h⟩ := exists_mem_eq_sup _ (univ_nonempty.image fun b => π (i, b)) number
    obtain ⟨b, -, rfl⟩ := mem_image.1 mem
    exact ⟨b, h⟩
  have inj : Injective last := fun i i' h => by
    obtain ⟨b, hb⟩ := attained i
    obtain ⟨b', hb'⟩ := attained i'
    exact congrArg Prod.fst (π.injective (number_injective (hb.symm.trans (h.trans hb'))))
  have lasts : (univ.image fun α => (trueClasses π α).sup number) = univ.image last := by
    ext n
    simp only [mem_image, mem_univ, true_and]
    rw [π.surjective.exists]
    simp only [Prod.exists, trueClasses_apply, exists_const, last]
  obtain ⟨σ, hσ⟩ := exists_ranking (Fintype.card_fin N) inj
  exact ⟨σ, fun i a => by rw [columnOf, lasts, trueClasses_apply, filter_image, card_image_of_injective _ inj, hσ]⟩

variable [Field K]

/-- The labels of a class are matched with the symbols in order. -/
def symbolOf (S : Classes K N) (α : Fin N × K) : K :=
  if h : #{α' ∈ S α | number α' < number α} < Fintype.card K then (Fintype.equivFin K).symm ⟨_, h⟩ else 0

/-- With the true classes, the symbols at each position are relabeled. -/
theorem exists_relabeling (π : Perm (Fin N × K)) (i : Fin N) :
    ∃ ρ : Perm K, ∀ a, symbolOf (trueClasses π) (π (i, a)) = ρ a := by
  have inj : Injective fun b => π (i, b) := fun _ _ h => congrArg Prod.snd (π.injective h)
  obtain ⟨r, hr⟩ := exists_ranking rfl (number_injective.comp inj)
  refine ⟨r.trans (Fintype.equivFin K).symm, fun a => ?_⟩
  have rank : #{α ∈ trueClasses π (π (i, a)) | number α < number (π (i, a))} = r a := by
    rw [trueClasses_apply, filter_image, card_image_of_injective _ inj, hr]
    rfl
  simp [symbolOf, rank]

/-- The row made from the sample `s`. A column takes the symbol of its label in `s`, and is filled from `fill` if it has
none. (With the true classes a column has at most one label, so the sum has one term.) -/
def toRow (S : Classes K N) (s : Fin w → Fin N × K) (fill : Fin N → K) : Fin N → K := fun i =>
  if ∃ u, columnOf S (s u) = i.1 then ∑ α ∈ univ.image s with columnOf S α = i.1, symbolOf S α else fill i

/-- **With the true classes, a sample of `c` becomes a disguise of `c`,** at the positions `I` that it reveals. -/
theorem exists_key (π : Perm (Fin N × K)) : ∃ (σ : Perm (Fin N)) (ρ : Fin N → Perm K),
    ∀ (c : Fin N → K) (I : Fin w → Fin N) (fill : Fin N → K), toRow (trueClasses π) (fun u => π (I u, c (I u))) fill =
      fun i => if ∃ u, I u = σ i then ρ i (c (σ i)) else fill i := by
  obtain ⟨σ, hσ⟩ := exists_shuffle π
  choose ρ hρ using exists_relabeling π
  refine ⟨σ.symm, fun i => ρ (σ.symm i), fun c I fill => funext fun i => ?_⟩
  have column (i' a) : columnOf (trueClasses π) (π (i', a)) = i.1 ↔ i' = σ.symm i := by
    rw [hσ, Fin.val_inj, eq_symm_apply]
  simp only [toRow, column]
  split_ifs with h
  · obtain ⟨u, hu⟩ := h
    rw [← hu, ← hρ]
    refine sum_eq_single_of_mem _ (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ u), (column _ _).2 hu⟩) fun α hα ne => ?_
    obtain ⟨u', -, rfl⟩ := mem_image.1 (mem_filter.1 hα).1
    exact absurd (by rw [(column _ _).1 (mem_filter.1 hα).2, hu]) ne
  · rfl

end PermutedCodes.Puzzles
