import PolynomialFactoring.Definitions

/-!
# Blocks and their index

General facts about the blocks of the equivalence relation that a relation generates, and about the index of
Definition 8.2.
-/

noncomputable section

namespace PolynomialFactoring

open Relation

variable {σ τ : Type} {ι : σ → τ}

/-- A property that passes along a relation, in both directions, passes along the equivalence that it generates. -/
theorem iff_along_eqvGen {R : σ → σ → Prop} {P : σ → Prop} (step : ∀ x y, R x y → (P x ↔ P y)) {x y : σ}
    (h : EqvGen R x y) : P x ↔ P y :=
  (congrArg (Quot.lift P fun x y r => propext (step x y r)) (Quot.eqvGen_sound h)).to_iff

/-- Blocks can be generated inside any part of a set that the relation does not leave. -/
theorem block_eq_image (inj : ι.Injective) {R : σ → σ → Prop} {R' : τ → τ → Prop}
    (agree : ∀ x y, R' (ι x) (ι y) ↔ R x y) (stays : ∀ x y, R' x y → (x ∈ Set.range ι ↔ y ∈ Set.range ι)) (u : σ) :
    {y | EqvGen R' (ι u) y} = ι '' {y | EqvGen R u y} := by
  refine Set.Subset.antisymm (fun y h => (iff_along_eqvGen (fun x y r => ?_) h).1 ⟨u, .refl u, rfl⟩) ?_
  · constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, rfl⟩ := (stays _ _ r).1 ⟨x, rfl⟩
      exact ⟨y, .trans _ _ _ hx (.rel _ _ ((agree x y).1 r)), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := (stays _ _ r).2 ⟨y, rfl⟩
      exact ⟨x, .trans _ _ _ hy (.symm _ _ (.rel _ _ ((agree x y).1 r))), rfl⟩
  · rintro _ ⟨y, h, rfl⟩
    exact (iff_along_eqvGen (P := fun y => EqvGen R' (ι u) (ι y)) (fun x y r =>
      have r := EqvGen.rel _ _ ((agree x y).2 r)
      ⟨fun h => h.trans _ _ _ r, fun h => h.trans _ _ _ (r.symm _ _)⟩) h).1 (.refl _)

theorem index_eq (E₁ E₂ : σ → σ → Prop) (u : σ) :
    index E₁ E₂ u = ((fun v => {x | E₁ v x}) '' {v | E₂ u v}).ncard :=
  congrArg Set.ncard (Set.ext fun _ => exists_congr fun _ => and_congr_right' eq_comm)

/-- An injection that maps blocks onto blocks preserves the index. -/
theorem index_image (inj : ι.Injective) {E₁ E₂ : σ → σ → Prop} {E₁' E₂' : τ → τ → Prop}
    (h₁ : ∀ u, {y | E₁' (ι u) y} = ι '' {y | E₁ u y}) (h₂ : ∀ u, {y | E₂' (ι u) y} = ι '' {y | E₂ u y}) (u : σ) :
    index E₁' E₂' (ι u) = index E₁ E₂ u := by
  rw [index_eq, index_eq, h₂, ← Set.ncard_image_of_injective (_ '' {v | E₂ u v}) (Set.image_injective.2 inj),
    Set.image_image, Set.image_image]
  simp only [h₁]

theorem block_eq_iff {R : σ → σ → Prop} {u v : σ} :
    {x | EqvGen R u x} = {x | EqvGen R v x} ↔ EqvGen R u v :=
  ⟨fun eq => (Set.ext_iff.1 eq v).2 (.refl v), fun h => Set.ext fun _ => ⟨(h.symm _ _).trans _ _ _, h.trans _ _ _⟩⟩

open Classical Finset in
/-- If the blocks of `E₁` in a block of `E₂` have at least `k` elements each, that block has `k` times the index. -/
theorem index_mul_le {α : Type} [Fintype α] {E₁ E₂ : α → α → Prop} (h₁ : Equivalence E₁) {u : α} {k : ℕ}
    (inside : ∀ x y, E₂ u x → E₁ x y → E₂ u y) (large : ∀ x, E₂ u x → k ≤ #{y | E₁ x y}) :
    index E₁ E₂ u * k ≤ #{x | E₂ u x} := by
  have : index E₁ E₂ u = #(({x | E₂ u x} : Finset α).image fun x => ({y | E₁ x y} : Set α)) := by
    rw [index, ← Set.ncard_coe_finset]
    exact congrArg _ (Set.ext fun _ => by simp [eq_comm])
  rw [this, card_eq_sum_card_image (fun x => ({y | E₁ x y} : Set α)) {x | E₂ u x}, ← smul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun _ h => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 h
  have hx := (mem_filter.1 hx).2
  refine (large x hx).trans (card_le_card fun y hy => ?_)
  have hy := (mem_filter.1 hy).2
  exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, inside x y hx hy⟩,
    Set.ext fun _ => ⟨h₁.trans hy, h₁.trans (h₁.symm hy)⟩⟩

/-- The index is not one if a block of `E₂` meets two blocks of `E₁`. -/
theorem index_ne_one {α : Type} {E₁ E₂ : α → α → Prop} {u v : α} (hu : E₂ u u) (hv : E₂ u v) (refl : E₁ v v)
    (apart : ¬ E₁ u v) : index E₁ E₂ u ≠ 1 := fun one => by
  obtain ⟨block, only⟩ := Set.ncard_eq_one.1 one
  have own {x : α} (h : E₂ u x) : {y | E₁ x y} = block := (Set.ext_iff.1 only _).1 ⟨x, h, rfl⟩
  exact apart ((Set.ext_iff.1 ((own hv).trans (own hu).symm) v).1 refl)

/-- Two functions with the same fibers take equally many values. -/
theorem ncard_image_congr {γ δ : Type} {S : Set σ} {f : σ → γ} {g : σ → δ}
    (iff : ∀ u ∈ S, ∀ v ∈ S, (f u = f v ↔ g u = g v)) : (f '' S).ncard = (g '' S).ncard := by
  have first : Set.InjOn Prod.fst ((fun u => (f u, g u)) '' S) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ eq
    exact Prod.ext eq ((iff u hu v hv).1 eq)
  have second : Set.InjOn Prod.snd ((fun u => (f u, g u)) '' S) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ eq
    exact Prod.ext ((iff u hu v hv).2 eq) eq
  simpa only [Set.image_image] using first.ncard_image.trans second.ncard_image.symm

end PolynomialFactoring
