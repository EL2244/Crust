import DeterminantPCP.Minors.Space
import Shared.Complexity.PolyTime.Search.Echelon
import Shared.Complexity.PolyTime.Search.Numbering

/-! # The space is computed in polynomial time -/

noncomputable section

namespace DeterminantPCP

open Complexity

variable {F : Type} [Field F] [Fintype F] [Coded F] {α : Type} {e : α → Tree}

/-- A space of logarithmic dimension can be listed in polynomial time. -/
theorem listed_vectors {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] {s : α → ℕ} (hι : Listed e ι)
    (logarithmic : PBound e fun a => 2 ^ s a) (c : ℕ) (le : ∀ a, Fintype.card (ι a) ≤ c * s a) :
    Listed e fun a => ι a → F :=
  hι.tables (logarithmic.two_pow_of_le_mul c le)

/-- Gaussian elimination gives coordinates on the space. -/
theorem exists_areCoordinates {ι σ : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, Coded (σ a)]
    [∀ a, Fintype (σ a)] [∀ a, DecidableEq (σ a)] (hι : Listed e ι) (hσ : Listed e σ) {u : ∀ a, ι a → σ a → F}
    (hu : PTime e u) :
    ∃ (m : α → ℕ) (pos : ∀ a, Fin (m a) → σ a × σ a) (B : ∀ a, σ a × σ a → Fin (m a) → F),
      PTime e m ∧ PTime e pos ∧ PTime e B ∧ ∀ a, AreCoordinates (u a) (pos a) (B a) := by
  classical
  have field : PField e fun _ => F := by polytime
  obtain ⟨K, hK, basis⟩ := PTime.exists_independent_spanning (v := fun a p b => offDiagonal (u a) p b) field (by polytime)
  obtain ⟨number, -, numbering⟩ := (Listed.coeFinset hK).exists_equivFin
  have hm := PTime.fintypeCard (Listed.coeFinset hK)
  obtain ⟨pos, hpos, is_pos⟩ : ∃ pos, PTime e pos ∧ pos = fun a k => ((number a).symm k).val := ⟨_, by polytime, rfl⟩
  obtain ⟨X, hX, solves⟩ := PTime.exists_mul_eq (A := fun a => Matrix.of fun b k => offDiagonal (u a) (pos a k) b)
    (B := fun a => Matrix.of fun b p => offDiagonal (u a) p b) field (.fin hm) (hσ.prod hσ) (by polytime) (by polytime)
  refine ⟨_, pos, fun a p k => X a k p, hm, hpos, by polytime, fun a => ?_⟩
  have spanned (p) : ∃ y : _ → F, ∑ k, y k • offDiagonal (u a) (pos a k) = offDiagonal (u a) p := by
    refine (Submodule.mem_span_range_iff_exists_fun F).1 <|
      Submodule.span_mono ?_ ((basis a).2.ge (Submodule.subset_span ⟨p, rfl⟩))
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨number a ⟨p, hp⟩, by simp [is_pos]⟩
  choose y hy using spanned
  have solved := solves a ⟨Matrix.of fun k p => y p k, by
    ext b p
    simpa [Matrix.mul_apply, Finset.sum_apply, mul_comm] using congrFun (hy p) b⟩
  refine ⟨?_, fun p b => by simpa [Matrix.mul_apply, mul_comm] using congrFun (congrFun solved b) p⟩
  subst is_pos
  exact LinearIndependent.comp (basis a).1 (number a).symm (number a).symm.injective

end DeterminantPCP
