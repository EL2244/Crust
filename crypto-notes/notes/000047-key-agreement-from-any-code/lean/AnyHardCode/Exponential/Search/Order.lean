import AnyHardCode.Exponential.Search.Sieve

/-! # The order of the minors

Let the group preserve a coloring whose classes have at most `m` columns. We use only sets of columns that cut at most one
class. Each has at most `2^m` images, so the stages of the search are small. -/

noncomputable section
namespace AnyHardCode
open Finset MulAction
open scoped Pointwise symmDiff

/-- A coloring of the columns. It only matters which colors are equal. -/
abbrev Coloring (n : ℕ) : Type := Fin n → Finset (Fin n)

namespace Sieve
variable {F : Type} [Field F] {n m T : ℕ} {c : Coloring n} {U U' V : Finset (Fin n)} {x : Code F n}

/-- The masks that preserve a coloring. -/
def preserving (F : Type) [Field F] (c : Coloring n) : Subgroup (Mask F n) where
  carrier := {g | ∀ i, c (g.perm i) = c i}
  one_mem' _ := rfl
  mul_mem' hg hh i := (hg _).trans (hh i)
  inv_mem' {g} hg i := by simpa using (hg (g.perm.symm i)).symm

/-- The set `U` cuts at most one color class. -/
def CutsOnce (c : Coloring n) (U : Finset (Fin n)) : Prop := ∃ a, ∀ i j, c i = c j → c i ≠ a → (i ∈ U ↔ j ∈ U)

theorem CutsOnce.compl (h : CutsOnce c U) : CutsOnce c Uᶜ := h.imp fun _ h i j eq ne => by simp [h i j eq ne]

/-- Such a set can grow: finish the class that is cut, or else begin another. -/
theorem CutsOnce.exists_insert (h : CutsOnce c U) {k : Fin n} (hk : k ∉ U) : ∃ i ∉ U, CutsOnce c (insert i U) := by
  obtain ⟨a, h⟩ := h
  by_cases unfinished : ∃ i ∉ U, c i = a
  · obtain ⟨i, hi, eq⟩ := unfinished
    exact ⟨i, hi, a, fun j j' => by have := h j j'; simp only [mem_insert]; grind⟩
  · exact ⟨k, hk, c k, fun j j' => by have := h j j'; simp only [mem_insert]; grind⟩

theorem CutsOnce.exists_erase (h : CutsOnce c U) {k : Fin n} (hk : k ∈ U) : ∃ i ∈ U, CutsOnce c (U.erase i) := by
  obtain ⟨i, hi, cuts⟩ := h.compl.exists_insert (k := k) (by simpa using hk)
  exact ⟨i, by simpa using hi, by simpa using cuts.compl⟩

variable (small : ∀ a, #{i | c i = a} ≤ m)
include small

/-- An image of such a set differs from it only inside the class that is cut. -/
theorem CutsOnce.few_images (h : CutsOnce c U) : (orbit (preserving F c) U).ncard ≤ 2 ^ m := by
  obtain ⟨a, h⟩ := h
  grw [← Nat.pow_le_pow_right two_pos (small a), ← card_powerset, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (· ∆ U) ?_ (symmDiff_left_injective U).injOn
  rintro _ ⟨⟨g, hg⟩, rfl⟩
  refine mem_powerset.2 fun i (hi : i ∈ (g.perm • U) ∆ U) => ?_
  have := h i (g.perm⁻¹ • i) (inv_mem hg i).symm
  rw [mem_symmDiff, ← inv_smul_mem_iff] at hi
  grind

theorem few_frames (hU' : CutsOnce c U') (hU : CutsOnce c U) (hV : CutsOnce c V) :
    (orbit (preserving F c) (U', U, V)).ncard ≤ (2 ^ m) ^ 3 := calc
  _ ≤ (orbit (preserving F c) U' ×ˢ orbit (preserving F c) U ×ˢ orbit (preserving F c) V).ncard :=
    Set.ncard_le_ncard (Set.range_subset_iff.2 fun g => ⟨mem_orbit _ g, mem_orbit _ g, mem_orbit _ g⟩)
  _ ≤ _ := by grw [Set.ncard_prod, Set.ncard_prod, hU'.few_images small, hU.few_images small, hV.few_images small, pow_three]

variable [Fintype F]

/-- A bound on the size of the stages. -/
abbrev stageSize (F : Type) [Fintype F] (m : ℕ) : ℕ := (2 ^ m) ^ 3 * 2 ^ Fintype.card F ^ 2

/-- To bring in a new column, start from the minor in which every column is punctured or shortened. -/
theorem Reaches.new_column {U₀ : Finset (Fin n)} (h : Reaches x (preserving F c) (stageSize F m) T (U₀, U', ∅))
    (hU' : CutsOnce c U') (hU : CutsOnce c U) : Reaches x (preserving F c) (stageSize F m) (T + 1) (U', U, U) :=
  h.step (Γ := {view x (U', U, U)}) (few_frames small hU' hU hU) (by simp [Nat.one_le_two_pow]) <| by
    simp +contextual [view, minor_self, Mask.smul_wordsOn, smul_columns]

/-- Puncture one column less. The new minor lies between two that are matched already. -/
theorem Reaches.unpuncture {i j : Fin n} (h : Reaches x (preserving F c) (stageSize F m) T (U, insert i U, insert j V))
    (hU : CutsOnce c U) (hU' : CutsOnce c (insert i U)) (hV : CutsOnce c V) (sub : V ⊆ U) :
    Reaches x (preserving F c) (stageSize F m) (T + 1) (U, insert i U, V) := by
  refine h.step (Γ := {minor x U ∅} ×ˢ Set.Icc (minor x U V) (minor x (insert i U) (insert j V))) (few_frames small hU hU' hV)
    (by simpa [Set.ncard_prod] using few_between x U V i j) fun g frame minors => ?_
  simp only [view, Prod.smul_mk, Prod.mk.injEq, smul_columns] at frame minors
  have lower : g • minor x U V = minor x U V := by
    rw [minor_eq_sup x sub, Submodule.smul_sup', Mask.smul_wordsOn, frame.2.2, minors.1]
  exact ⟨minors.1, lower.ge.trans (smul_mono_right g (minor_mono x (subset_insert _ _) Subset.rfl)),
    (smul_mono_right g (minor_mono x Subset.rfl (subset_insert _ _))).trans minors.2.le⟩

theorem Reaches.unpuncture_all {i : Fin n} (h : Reaches x (preserving F c) (stageSize F m) T (U, insert i U, V))
    (hU : CutsOnce c U) (hU' : CutsOnce c (insert i U)) (hV : CutsOnce c V) (sub : V ⊆ U) :
    Reaches x (preserving F c) (stageSize F m) (T + #V) (U, insert i U, ∅) := by
  induction card : #V generalizing V T with
  | zero => rwa [card_eq_zero.1 card] at h
  | succ k ih =>
    obtain ⟨_, mem⟩ := card_pos.1 (show 0 < #V by omega)
    obtain ⟨j, hj, cuts⟩ := hV.exists_erase mem
    have sub' := (erase_subset j V).trans sub
    rw [← insert_erase hj] at h
    exact (ih (h.unpuncture small hU hU' cuts sub') cuts sub' (by rw [card_erase_of_mem hj]; omega)).mono (by omega)

/-- The search reaches the whole code in `O(n²)` stages. -/
theorem reaches_all (x : Code F n) : ∃ U₀, Reaches x (preserving F c) (stageSize F m) (n * (n + 2)) (U₀, univ, ∅) := by
  have rows (k) (le : k ≤ n) :
      ∃ U₀ U, #U = k ∧ CutsOnce c U ∧ Reaches x (preserving F c) (stageSize F m) (k * (n + 2)) (U₀, U, ∅) := by
    induction k with
    | zero => exact ⟨∅, ∅, rfl, ⟨∅, by simp⟩, Reaches.start.mono (Nat.zero_le _)⟩
    | succ k ih =>
      obtain ⟨U₀, U, card, hU, h⟩ := ih (by omega)
      obtain ⟨_, mem⟩ := card_pos.1 (show 0 < #Uᶜ by rw [card_compl, Fintype.card_fin]; omega)
      obtain ⟨i, hi, hU'⟩ := hU.exists_insert (mem_compl.1 mem)
      have row := ((h.new_column small hU hU').unpuncture small hU hU' hU Subset.rfl).unpuncture_all small hU hU' hU
        Subset.rfl
      exact ⟨U, insert i U, by rw [card_insert_of_notMem hi, card], hU', row.mono (by rw [Nat.succ_mul]; omega)⟩
  obtain ⟨U₀, U, card, -, h⟩ := rows n le_rfl
  exact ⟨U₀, eq_univ_of_card U (by simpa using card) ▸ h⟩

end Sieve
end AnyHardCode
