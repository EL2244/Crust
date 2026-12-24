import SearchToDecision.Codes.Monomial

/-!
# Indices

The count of Section 3.2 runs over all ways of choosing `e` columns and a nonzero scalar for each. Such a choice is an *index*.
The monomial maps permute the indices, transitively, and that is why equivalent codes have the same count.
-/

noncomputable section
namespace SearchToDecision
open Matrix MonomialMap
open Fintype (card)

/-- A column and a nonzero scalar for each element of `E`. -/
abbrev Index (F : Type) [Field F] (E ι : Type) : Type := E → ι × Fˣ

variable {F E ι : Type} [Field F]

/-- If `x` names a multiple of a column of `Y g`, then `g • x` names the same vector as a multiple of a column of `Y`. Through
this action the monomial maps also act on indices, and on lists of indices. -/
instance : MulAction (MonomialMap F ι) (ι × Fˣ) where
  smul g x := (g.perm x.1, g.scalar x.1 * x.2)
  one_smul _ := Prod.ext rfl (one_mul _)
  mul_smul _ _ _ := Prod.ext rfl (mul_assoc _ _ _)

@[simp] theorem MonomialMap.smul_def (g : MonomialMap F ι) (x : ι × Fˣ) : g • x = (g.perm x.1, g.scalar x.1 * x.2) := rfl

namespace Index

/-- The columns of `ν` are distinct, and none of them is among the marked columns `B`. -/
structure Valid (ν : Index F E ι) (B : Finset ι) : Prop where
  distinct : Function.Injective fun i => (ν i).1
  unmarked : ∀ i, (ν i).1 ∉ B

/-- Multiplies the scalars of the components in `S` by `α`. -/
def rescale (ν : Index F E ι) (α : Fˣ) (S : E → Bool) : Index F E ι := fun i => ((ν i).1, if S i then α * (ν i).2 else (ν i).2)

variable {ν ν' : Index F E ι} {B : Finset ι} {g : MonomialMap F ι}

theorem smul_eq_self (hg : g ∈ fixing F B) (marked : ∀ i, (ν i).1 ∈ B) : g • ν = ν :=
  funext fun i => by simp [hg _ (marked i)]

theorem smul_rescale (ν : Index F E ι) (g : MonomialMap F ι) (α : Fˣ) (S : E → Bool) : g • ν.rescale α S = (g • ν).rescale α S :=
  funext fun i => by by_cases chosen : S i <;> simp [rescale, chosen, mul_left_comm]

theorem Valid.smul (valid : ν.Valid B) (hg : g ∈ fixing F B) : (g • ν).Valid B :=
  ⟨g.perm.injective.comp valid.distinct, fun i (marked : g.perm (ν i).1 ∈ B) =>
    valid.unmarked i (by rwa [g.perm.injective (hg _ marked).1] at marked)⟩

theorem valid_smul_iff (hg : g ∈ fixing F B) : (g • ν).Valid B ↔ ν.Valid B :=
  ⟨fun valid => inv_smul_smul g ν ▸ valid.smul (inv_mem hg), fun valid => valid.smul hg⟩

theorem Valid.rescale (valid : ν.Valid B) (α : Fˣ) (S : E → Bool) : (ν.rescale α S).Valid B := ⟨valid.distinct, valid.unmarked⟩

/-- The monomial maps that fix `B` act transitively on the valid indices. -/
theorem exists_smul_eq [Finite E] (valid : ν.Valid B) (valid' : ν'.Valid B) : ∃ g ∈ fixing F B, g • ν = ν' := by
  have injective {ν : Index F E ι} (valid : ν.Valid B) : Function.Injective (Sum.elim (fun i => (ν i).1) fun b : B => b.1) :=
    valid.distinct.sumElim Subtype.val_injective fun i b same => valid.unmarked i (by rw [same]; exact b.2)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _ (injective valid) (injective valid')
  obtain ⟨γ, chosen, others⟩ : ∃ γ : ι → Fˣ, (∀ i, γ (ν i).1 = (ν' i).2 * (ν i).2⁻¹) ∧ ∀ c, (¬∃ i, (ν i).1 = c) → γ c = 1 :=
    ⟨_, valid.distinct.extend_apply (fun i => (ν' i).2 * (ν i).2⁻¹) fun _ => 1,
      Function.extend_apply' (f := fun i => (ν i).1) (fun i => (ν' i).2 * (ν i).2⁻¹) fun _ => 1⟩
  refine ⟨⟨σ, γ⟩, fun b hb => ⟨hσ (.inr ⟨b, hb⟩), others b ?_⟩, funext fun i => Prod.ext (hσ (.inl i)) ?_⟩
  · rintro ⟨i, rfl⟩
    exact valid.unmarked i hb
  · exact (congrArg (· * (ν i).2) (chosen i)).trans (inv_mul_cancel_right _ _)

/-! ## An index as a pair of matrices -/

variable [DecidableEq ι]

/-- The columns of `Y * ν.select` are the chosen multiples of the chosen columns of `Y`. -/
def select (ν : Index F E ι) : Matrix ι E F := .of fun c i => if c = (ν i).1 then ((ν i).2 : F) else 0

/-- The rows of `ν.place` are the unit vectors at the chosen columns, divided by the chosen scalars. -/
def place (ν : Index F E ι) : Matrix E ι F := .of fun i c => if c = (ν i).1 then ((ν i).2 : F)⁻¹ else 0

section
variable [Fintype ι] (ν g)

theorem mul_select_apply {ρ : Type} (Y : Matrix ρ ι F) (r : ρ) (i : E) : (Y * ν.select) r i = Y r (ν i).1 * (ν i).2 := by
  simp [Matrix.mul_apply, select]

theorem matrix_mul_select : g.matrix * ν.select = (g • ν).select := by
  ext c i
  rw [mul_select_apply]
  by_cases same : c = g.perm (ν i).1 <;> simp [select, MonomialMap.matrix, same]

theorem place_mul_matrix : (g • ν).place * g.matrix = ν.place := by
  ext i c
  rw [mul_matrix_apply]
  by_cases same : c = (ν i).1 <;> simp [place, same]

end

/-! ## The columns of a random index -/

variable [Fintype E]

/-- The set of chosen columns. -/
def columns (ν : Index F E ι) : Finset ι := Finset.univ.image fun i => (ν i).1

theorem mem_columns (ν : Index F E ι) (i : E) : (ν i).1 ∈ ν.columns := Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩

theorem card_columns_le (ν : Index F E ι) : ν.columns.card ≤ card E := Finset.card_image_le

theorem Valid.card_columns (valid : ν.Valid B) : ν.columns.card = card E := Finset.card_image_of_injective _ valid.distinct

/-- At least `d` columns of `ν'` are not columns of `ν`. -/
def Far (d : ℕ) (ν ν' : Index F E ι) : Prop := d ≤ (ν'.columns \ ν.columns).card

variable [Fintype F] [Fintype ι] [Nonempty ι]

section
omit [DecidableEq ι]

theorem pr_column_mem (C : Finset ι) : ℙ[x : ι × Fˣ, x.1 ∈ C] = C.card / card ι :=
  (pr_unif_fst (· ∈ C)).trans (pr_unif_mem C)

theorem pr_same_column_le {i j : E} (ne : j ≠ i) : ℙ[ν : Index F E ι, (ν i).1 = (ν j).1] ≤ 1 / card ι := by
  classical
  rw [unif_pi, Law.pr_pi_update _ i]
  refine Law.ex_le_const _ fun ν => le_of_eq ?_
  simpa [Function.update_of_ne ne] using pr_column_mem (F := F) {(ν j).1}

/-- Nearly every index is valid. -/
theorem pr_not_valid_le (B : Finset ι) : ℙ[ν : Index F E ι, ¬ν.Valid B] ≤ card E * (card E + B.card) / card ι := by
  have repeated (p : E × E) : ℙ[ν : Index F E ι, p.2 ≠ p.1 ∧ (ν p.1).1 = (ν p.2).1] ≤ 1 / card ι := by
    by_cases same : p.2 = p.1
    · exact (Law.pr_eq_zero _ fun _ h => h.1 same).trans_le (by positivity)
    · exact (Law.pr_mono _ fun _ h => h.2).trans (pr_same_column_le same)
  have marked (i : E) : ℙ[ν : Index F E ι, (ν i).1 ∈ B] ≤ B.card / card ι := by
    rw [unif_pi]
    exact ((Law.pr_pi_apply (fun _ : E => unif (ι × Fˣ)) i fun x => x.1 ∈ B).trans (pr_column_mem B)).le
  calc ℙ[ν : Index F E ι, ¬ν.Valid B]
      ≤ ℙ[ν : Index F E ι, ∃ p : E × E, p.2 ≠ p.1 ∧ (ν p.1).1 = (ν p.2).1] + ℙ[ν : Index F E ι, ∃ i, (ν i).1 ∈ B] :=
        Law.pr_le_add _ fun ν invalid => by_contra fun neither => invalid
          ⟨fun i j same => by_contra fun ne => neither (.inl ⟨(i, j), Ne.symm ne, same⟩), fun i mem => neither (.inr ⟨i, mem⟩)⟩
    _ ≤ card (E × E) * (1 / card ι) + card E * (B.card / card ι) :=
        add_le_add (Law.pr_exists_le_card_mul_const _ repeated) (Law.pr_exists_le_card_mul_const _ marked)
    _ = card E * (card E + B.card) / card ι := by rw [Fintype.card_prod]; push_cast; ring

end

/-- A random index is unlikely to have many of its columns in a small set. -/
theorem pr_many_columns_le (C : Finset ι) (d : ℕ) :
    ℙ[ν : Index F E ι, d ≤ (Finset.univ.filter fun i => (ν i).1 ∈ C).card] ≤ 2 ^ card E * (C.card / card ι : ℝ) ^ d := by
  classical
  have each (J : Finset E) : ℙ[ν : Index F E ι, J.card = d ∧ ∀ i ∈ J, (ν i).1 ∈ C] ≤ (C.card / card ι : ℝ) ^ d := by
    by_cases size : J.card = d
    · refine (Law.pr_mono _ fun _ h => h.2).trans_eq ?_
      rw [unif_pi, Law.pr_pi_forall_mem _ J fun _ (x : ι × Fˣ) => x.1 ∈ C, Finset.prod_const, pr_column_mem, size]
    · exact (Law.pr_eq_zero _ fun _ h => size h.1).trans_le (by positivity)
  refine le_trans (Law.pr_mono _ fun ν many => ?_) ((Law.pr_exists_le_card_mul_const _ each).trans_eq (by simp))
  obtain ⟨J, sub, size⟩ := Finset.exists_subset_card_eq many
  exact ⟨J, size, fun i hi => (Finset.mem_filter.1 (sub hi)).2⟩

end Index

end SearchToDecision
