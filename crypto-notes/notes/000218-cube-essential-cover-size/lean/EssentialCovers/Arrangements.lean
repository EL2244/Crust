import EssentialCovers.Basic

/-!
# Equations and hyperplanes

Two tests of the definitions. Essential covers have the same sizes whether a hyperplane is given by an equation or as an affine
subspace, and whether the equations form a set or a numbered list.
-/

noncomputable section

open Finset Module

namespace EssentialCovers

variable {K : Type*} [Field K] {n : ℕ} {C : Finset (Equation K n)} {e : Equation K n} {i : Fin n} {y : Fin n → K}

namespace Equation

/-- The left-hand side of an equation, as a linear form. -/
def form (e : Equation K n) : Dual K (Fin n → K) := dotProductEquiv K (Fin n) e.coeff

/-- The points that satisfy an equation. -/
def solutions (e : Equation K n) : AffineSubspace K (Fin n → K) := (affineSpan K {e.rhs}).comap e.form.toAffineMap

theorem mem_solutions : y ∈ e.solutions ↔ e.Holds y := AffineSubspace.mem_affineSpan_singleton K K

theorem exists_holds (hi : e.coeff i ≠ 0) : ∃ y, e.Holds y :=
  ⟨Pi.single i (e.rhs / e.coeff i), (dotProduct_single ..).trans (mul_div_cancel₀ _ hi)⟩

/-- If there are any solutions, then they are a translate of the kernel of the form. -/
theorem Holds.solutions_eq (holds : e.Holds y) : e.solutions = .mk' y e.form.ker := by
  ext x
  simp [solutions, sub_eq_zero, show e.form y = e.rhs from holds]

/-- An equation involves a variable exactly when its hyperplane is not parallel to that axis. -/
theorem single_mem_direction (h : IsHyperplane e.solutions) : Pi.single i 1 ∈ e.solutions.direction ↔ e.coeff i = 0 := by
  obtain ⟨y, hy⟩ := h.1
  simp [(mem_solutions.1 hy).solutions_eq, form]

/-- An equation defines a hyperplane exactly when it has a nonzero coefficient. -/
theorem isHyperplane_solutions : IsHyperplane e.solutions ↔ ∃ i, e.coeff i ≠ 0 := by
  constructor
  · rintro ⟨⟨y, hy⟩, dimension⟩
    refine Function.ne_iff.1 fun (zero : e.coeff = 0) => ?_
    rw [(mem_solutions.1 hy).solutions_eq, AffineSubspace.direction_mk', form, zero, map_zero, LinearMap.ker_zero] at dimension
    simp at dimension
  · rintro ⟨i, hi⟩
    obtain ⟨y, holds⟩ := exists_holds hi
    have nonzero : e.form ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 (Function.ne_iff.2 ⟨i, hi⟩)
    refine ⟨⟨y, mem_solutions.2 holds⟩, ?_⟩
    rw [holds.solutions_eq, AffineSubspace.direction_mk', Dual.finrank_ker_add_one_of_ne_zero nonzero, finrank_fin_fun]

end Equation

open Equation

/-- Every hyperplane has an equation. -/
theorem IsHyperplane.exists_equation {H : AffineSubspace K (Fin n → K)} (h : IsHyperplane H) :
    ∃ e : Equation K n, e.solutions = H := by
  obtain ⟨⟨p, hp⟩, dimension⟩ := h
  have whole := finrank_fin_fun K (n := n)
  obtain ⟨f, nonzero, vanishes⟩ := H.direction.exists_le_ker_of_lt_top (Submodule.lt_top_of_finrank_lt_finrank (by omega))
  have kernel : H.direction = f.ker :=
    Submodule.eq_of_le_of_finrank_eq vanishes (by have := Dual.finrank_ker_add_one_of_ne_zero nonzero; omega)
  obtain ⟨a, rfl⟩ := (dotProductEquiv K (Fin n)).surjective f
  refine ⟨⟨a, a ⬝ᵥ p⟩, ?_⟩
  rw [Holds.solutions_eq (e := ⟨a, a ⬝ᵥ p⟩) (y := p) rfl, form, ← kernel, AffineSubspace.mk'_eq hp]

open scoped Classical

theorem isCover_iff_subset : IsCover C ↔ cube K n ⊆ ⋃ H ∈ C.image solutions, H := by
  simp [IsCover, Set.subset_def, mem_solutions]

/-- The equations of an essential cover define different hyperplanes. -/
theorem IsEssentialCover.injOn_solutions (h : IsEssentialCover C) : Set.InjOn solutions (C : Set (Equation K n)) := by
  intro e he e' he' same
  by_contra different
  refine h.irredundant (C.erase e') (erase_ssubset he') fun y vertex => ?_
  obtain ⟨f, hf, holds⟩ := h.isCover y vertex
  obtain rfl | other := eq_or_ne f e'
  · exact ⟨e, mem_erase.2 ⟨different, he⟩, mem_solutions.1 (same ▸ mem_solutions.2 holds)⟩
  · exact ⟨f, mem_erase.2 ⟨other, hf⟩, holds⟩

/-- With one equation for each hyperplane, the two definitions agree. -/
theorem isEssentialArrangement_iff (injective : Set.InjOn solutions (C : Set (Equation K n))) :
    IsEssentialArrangement (C.image solutions) ↔ IsEssentialCover C := by
  have hyperplanes : (∀ H ∈ C.image solutions, IsHyperplane H) ↔ ∀ e ∈ C, ∃ i, e.coeff i ≠ 0 := by
    simp only [forall_mem_image, isHyperplane_solutions]
  have irredundant : (∀ 𝓖 ⊂ C.image solutions, ¬ cube K n ⊆ ⋃ H ∈ 𝓖, H) ↔ ∀ D ⊂ C, ¬ IsCover D := by
    have proper {D} (hD : D ⊆ C) : D.image solutions ⊂ C.image solutions ↔ D ⊂ C := by
      simp only [← coe_ssubset, coe_image]
      exact injective.image_ssubset_image_iff (coe_subset.2 hD) subset_rfl
    simp only [isCover_iff_subset]
    refine ⟨fun h D hD => h _ ((proper hD.subset).2 hD), fun h 𝓖 h𝓖 => ?_⟩
    obtain ⟨D, hD, rfl⟩ := subset_image_iff.1 h𝓖.subset
    exact h D ((proper hD).1 h𝓖)
  have axes (h : ∀ e ∈ C, ∃ i, e.coeff i ≠ 0) :
      (∀ i, ∃ H ∈ C.image solutions, Pi.single i 1 ∉ H.direction) ↔ ∀ i, ∃ e ∈ C, e.coeff i ≠ 0 := by
    simp only [exists_mem_image]
    exact forall_congr' fun i => exists_congr fun e => and_congr_right fun he =>
      (single_mem_direction (isHyperplane_solutions.2 (h e he))).not
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨hyperplanes.1 a, isCover_iff_subset.2 b, irredundant.1 c, (axes (hyperplanes.1 a)).1 d⟩,
    fun ⟨a, b, c, d⟩ => ⟨hyperplanes.2 a, isCover_iff_subset.1 b, irredundant.2 c, (axes a).2 d⟩⟩

/-- The two definitions allow exactly the same sizes. -/
theorem exists_arrangement_iff (m : ℕ) :
    (∃ 𝓗 : Finset (AffineSubspace K (Fin n → K)), IsEssentialArrangement 𝓗 ∧ #𝓗 = m) ↔
      ∃ C : Finset (Equation K n), IsEssentialCover C ∧ #C = m := by
  constructor
  · rintro ⟨𝓗, essential, rfl⟩
    -- Choose one equation for each hyperplane.
    obtain ⟨C, -, injective, rfl⟩ := exists_subset_injOn_image_eq_of_surjOn (f := solutions) Set.univ 𝓗
      fun H hH => by simpa using (essential.hyperplanes H hH).exists_equation
    exact ⟨C, (isEssentialArrangement_iff injective).1 essential, (card_image_of_injOn injective).symm⟩
  · rintro ⟨C, essential, rfl⟩
    exact ⟨_, (isEssentialArrangement_iff essential.injOn_solutions).2 essential,
      card_image_of_injOn essential.injOn_solutions⟩

/-- Numbered equations, each with a vertex to itself, allow the same sizes too. -/
theorem exists_system_iff (hn : 1 ≤ n) (m : ℕ) :
    (∃ (a : Fin m → Fin n → K) (b : Fin m → K), (∀ y ∈ cube K n, ∃ j, a j ⬝ᵥ y = b j) ∧
      (∀ j, ∃ y ∈ cube K n, ∀ l, a l ⬝ᵥ y = b l ↔ l = j) ∧ ∀ i, ∃ j, a j i ≠ 0) ↔
      ∃ C : Finset (Equation K n), IsEssentialCover C ∧ #C = m := by
  constructor
  · rintro ⟨a, b, cover, own, every⟩
    choose y vertex alone using own
    let E (j : Fin m) : Equation K n := ⟨a j, b j⟩
    have holds (l j) : (E l).Holds (y j) ↔ l = j := alone j l
    have injective : E.Injective := fun l j same => (holds l j).1 (same ▸ (holds j j).2 rfl)
    refine ⟨univ.image E, ⟨forall_mem_image.2 fun j _ => ?_, fun x hx => ?_, irredundant_of_own_vertices ?_, fun i => ?_⟩, ?_⟩
    · -- An equation with no variable that holds at its own vertex holds at all the others.
      by_contra! zero
      obtain ⟨l, hl⟩ := every ⟨0, hn⟩
      have constant (x : Fin n → K) : a j ⬝ᵥ x = 0 := sum_eq_zero fun i _ => mul_eq_zero_of_left (zero i) _
      obtain rfl : j = l := (alone l j).1 ((constant _).trans ((constant _).symm.trans ((alone j j).2 rfl)))
      exact hl (zero _)
    · exact (cover x hx).elim fun j hj => ⟨E j, mem_image_of_mem _ (mem_univ j), hj⟩
    · exact forall_mem_image.2 fun j _ => ⟨y j, vertex j, forall_mem_image.2 fun l _ hl => congrArg E ((holds l j).1 hl)⟩
    · exact (every i).elim fun j hj => ⟨E j, mem_image_of_mem _ (mem_univ j), hj⟩
    · rw [card_image_of_injective _ injective, card_univ, Fintype.card_fin]
  · rintro ⟨C, essential, rfl⟩
    let E := C.equivFin.symm
    refine ⟨fun j => (E j).val.coeff, fun j => (E j).val.rhs, fun y vertex => ?_, fun j => ?_, fun i => ?_⟩
    · obtain ⟨e, he, holds⟩ := essential.isCover y vertex
      obtain ⟨j, hj⟩ := E.surjective ⟨e, he⟩
      exact ⟨j, show (E j).val.Holds y from hj ▸ holds⟩
    · obtain ⟨y, vertex, missed⟩ := not_isCover_iff.1 (essential.irredundant _ (erase_ssubset (E j).2))
      have only (e) (he : e ∈ C) (holds : e.Holds y) : e = E j := by_contra fun other => missed e (mem_erase.2 ⟨other, he⟩) holds
      refine ⟨y, vertex, fun l => ⟨fun holds => E.injective (Subtype.ext (only _ (E l).2 holds)), ?_⟩⟩
      rintro rfl
      obtain ⟨e, he, holds⟩ := essential.isCover y vertex
      exact show (E l).val.Holds y from only e he holds ▸ holds
    · obtain ⟨e, he, nonzero⟩ := essential.every_variable i
      obtain ⟨j, hj⟩ := E.surjective ⟨e, he⟩
      exact ⟨j, show (E j).val.coeff i ≠ 0 from hj ▸ nonzero⟩

end EssentialCovers
