import AndGates.Background.Subspaces
import Shared.Probability.Fourier.Cube

/-!
# Cells

A *cell* is an affine subspace. A set is *tiled* if it is partitioned into cells of one dimension, whose directions may
vary. A sum over such a set can be estimated one cell at a time, and a sum over the intersection of two such sets one
overlap at a time.
-/

noncomputable section

namespace AndGates.Average

open Complexity Finset Module

variable {X Y : Type} [AddCommGroup X] [Module 𝔽₂ X] [AddCommGroup Y] [Module 𝔽₂ Y]

/-- The set `R` is partitioned into cells of dimension `r`, and the cell of `t` is `t + U t`. -/
structure Tiled (r : ℕ) (U : X → Submodule 𝔽₂ X) (R : Finset X) : Prop where
  finrank_eq : ∀ t ∈ R, finrank 𝔽₂ (U t) = r
  slide : ∀ t ∈ R, ∀ a ∈ U t, t + a ∈ R ∧ U (t + a) = U t

variable {r : ℕ} {U U' : X → Submodule 𝔽₂ X} {R R' : Finset X}

/-- Cells can be selected by their directions. -/
theorem Tiled.filter (h : Tiled r U R) (p : Submodule 𝔽₂ X → Prop) [DecidablePred fun t => p (U t)] :
    Tiled r U {t ∈ R | p (U t)} where
  finrank_eq t ht := h.finrank_eq t (mem_filter.1 ht).1
  slide t ht a ha := by
    obtain ⟨mem, same⟩ := h.slide t (mem_filter.1 ht).1 a ha
    exact ⟨mem_filter.2 ⟨mem, same ▸ (mem_filter.1 ht).2⟩, same⟩

variable [Fintype X]

open Classical in
/-- The points of the affine subspace `t + V`. -/
def cell (t : X) (V : Submodule 𝔽₂ X) : Finset X := (AffineSubspace.mk' t V : Set X).toFinset

theorem mem_cell {t t' : X} {V : Submodule 𝔽₂ X} : t' ∈ cell t V ↔ t + t' ∈ V := by
  simp [cell, ZModModule.sub_eq_add, add_comm]

theorem cell_eq {t t' : X} {V : Submodule 𝔽₂ X} (h : t' ∈ cell t V) : cell t V = cell t' V := by
  ext a
  rw [mem_cell, mem_cell, ← V.add_mem_iff_right (y := t' + a) (mem_cell.1 h), add_assoc, add_add_cancel_left]

theorem sum_cell (t : X) (V : Submodule 𝔽₂ X) (φ : X → ℝ) :
    ∑ t' ∈ cell t V, φ t' = 2 ^ finrank 𝔽₂ V * (unif V).ex fun a => φ (t + a) := by
  have := Fintype.ofFinite V
  have card : (2 : ℝ) ^ finrank 𝔽₂ V = Fintype.card V := by simp [← Nat.card_eq_fintype_card, card_submodule]
  rw [card, ← sum_eq_card_mul_ex_unif]
  exact sum_bij' (fun t' h => ⟨t + t', mem_cell.1 h⟩) (fun a _ => t + a) (by simp) (by simp [mem_cell, add_add_cancel_left])
    (by simp [add_add_cancel_left]) (by simp [add_add_cancel_left]) (by simp [add_add_cancel_left])

theorem card_cell (t : X) (V : Submodule 𝔽₂ X) : #(cell t V) = 2 ^ finrank 𝔽₂ V :=
  Nat.cast_injective (R := ℝ) (by simpa using sum_cell t V fun _ => 1)

/-- A linear map sends a cell onto a cell, with fibers of equal size. -/
theorem sum_cell_comp [Finite Y] (t : X) (V : Submodule 𝔽₂ X) (f : X →ₗ[𝔽₂] Y) [Fintype (V.map f)] (φ : Y → ℝ) :
    ∑ t' ∈ cell t V, φ (f t') = 2 ^ finrank 𝔽₂ ↥(V ⊓ LinearMap.ker f) * ∑ b : V.map f, φ (f t + b) := by
  have uniform := law_of_surjective (f.submoduleMap V).toAddMonoidHom (f.submoduleMap_surjective V)
  rw [sum_cell, sum_eq_card_mul_ex_unif, ← ex_unif_comp uniform, ← Nat.card_eq_fintype_card, card_submodule,
    ← V.finrank_map_add_finrank_inf_ker f]
  simp [pow_add, mul_assoc, mul_left_comm]

/-- A sum over a tiled set does not change if each term is replaced by the average over its cell. -/
theorem Tiled.sum_eq (h : Tiled r U R) (φ : X → ℝ) : ∑ t ∈ R, φ t = ∑ t ∈ R, (∑ t' ∈ cell t (U t), φ t') / 2 ^ r := by
  have symm {t t'} (ht : t ∈ R) (ht' : t' ∈ cell t (U t)) : t ∈ cell t' (U t') ∧ t' ∈ R := by
    obtain ⟨mem, same⟩ := add_add_cancel_left t t' ▸ h.slide t ht _ (mem_cell.1 ht')
    exact ⟨by rwa [mem_cell, same, add_comm, ← mem_cell], mem⟩
  rw [← sum_div, sum_comm' (t' := R) (s' := fun t => cell t (U t)) fun t t' =>
    ⟨fun h => symm h.1 h.2, fun h => (symm h.2 h.1).symm⟩, sum_div]
  exact sum_congr rfl fun t ht => by simp [card_cell, h.finrank_eq t ht]

variable [DecidableEq X] {φ : X → ℝ} {β : ℝ}

theorem Tiled.sum_inter_le (h : Tiled r U R) {S : Finset X} (bound : ∀ t ∈ R, ∑ t' ∈ cell t (U t) ∩ S, φ t' ≤ β) :
    ∑ t ∈ R ∩ S, φ t ≤ #R * (β / 2 ^ r) := by
  rw [← sum_ite_mem, h.sum_eq, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun t ht => ?_
  grw [sum_ite_mem, bound t ht]

/-- Two tiled sets meet in overlaps, one for each pair of cells, and an overlap is empty or a smaller cell. -/
theorem Tiled.sum_overlaps_le (h : Tiled r U R) (h' : Tiled r U' R') (nonneg : 0 ≤ β)
    (bound : ∀ t ∈ R, ∀ V ≤ U t, ∀ t₀, ∑ t ∈ cell t₀ V, φ t ≤ β) :
    ∑ t ∈ R ∩ R', φ t ≤ #R * (#R' * (β / 2 ^ r) / 2 ^ r) := by
  refine h.sum_inter_le fun t ht => ?_
  rw [inter_comm]
  refine h'.sum_inter_le fun t' _ => ?_
  obtain empty | ⟨t₀, common⟩ := (cell t' (U' t') ∩ cell t (U t)).eq_empty_or_nonempty
  · rwa [empty, sum_empty]
  · rw [cell_eq (mem_inter.1 common).1, cell_eq (mem_inter.1 common).2]
    exact (sum_congr (by ext; simp [mem_cell]) fun _ _ => rfl).trans_le (bound t ht (U' t' ⊓ U t) inf_le_right t₀)

end AndGates.Average
