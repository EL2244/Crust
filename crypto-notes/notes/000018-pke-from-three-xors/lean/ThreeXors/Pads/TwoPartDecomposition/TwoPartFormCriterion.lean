import ThreeXors.ThreeObjects.MatrixAndFunction.LocalAndComposedGenerators

/-! # Recognizing a two-part form

The definition of a two-part form (`TwoForm`, Definition 18.24) asks for exactly 2^a₁ and 2^a₂ products. Any index sets
of at most these sizes will do (`twoForm_mk`). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.LocalGenerators
open Finset Notions Pke.Keys Pke.BiasedNoise.Node

/-- The two sums of a two-part form may have fewer terms, since they can be filled up with zeros. -/
theorem twoForm_mk {X L J₁ J₂ : Type} [Fintype L] [Nonempty L] [Fintype J₁] [Fintype J₂] {D : L → (X → F2) → Finset X}
    {Z : Fin 2 → (X → F2) → Finset X} {a₁ a₂ : ℕ} (c₁ : Fintype.card J₁ ≤ 2 ^ a₁) (c₂ : Fintype.card J₂ ≤ 2 ^ a₂)
    (h : J₁ → L → Table X) (E W : J₂ → Table X) (hh : ∀ ι l, Free (D l) (h ι l)) (hE : ∀ c, Free (Z 0) (E c))
    (hW : ∀ c, Free (Z 1) (W c)) {T : Table X} (eq : T = ∑ ι, ∏ l, h ι l + ∑ c, E c * W c) : TwoForm D Z a₁ a₂ T := by
  classical
  -- Embed both index sets, and put the zero table, which is blind to everything, at the other indices.
  obtain ⟨e₁⟩ : Nonempty (J₁ ↪ (Fin a₁ → F2)) := Function.Embedding.nonempty_of_card_le (by simpa using c₁)
  obtain ⟨e₂⟩ : Nonempty (J₂ ↪ (Fin a₂ → F2)) := Function.Embedding.nonempty_of_card_le (by simpa using c₂)
  have ext {D' : (X → F2) → Finset X} {F : J₂ → Table X} (hF : ∀ c, Free D' (F c)) (c) :
      Free D' (Function.extend e₂ F 0 c) := by
    by_cases hi : ∃ a, e₂ a = c
    · obtain ⟨a, rfl⟩ := hi
      rw [e₂.injective.extend_apply]; exact hF a
    · rw [Function.extend_apply' _ _ _ hi]; exact fun _ _ _ => rfl
  refine ⟨Function.extend e₁ h 0, Function.extend e₂ E 0, Function.extend e₂ W 0, fun i l => ?_, ext hE, ext hW, ?_⟩
  · by_cases hi : ∃ a, e₁ a = i
    · obtain ⟨a, rfl⟩ := hi
      rw [e₁.injective.extend_apply]; exact hh a l
    · rw [Function.extend_apply' _ _ _ hi]; exact fun _ _ _ => rfl
  -- The new terms do not change the sums.
  rw [eq]
  congr 1
  · refine Fintype.sum_of_injective e₁ e₁.injective _ _ (fun i hi => ?_) fun i => ?_
    · rw [Function.extend_apply' _ _ _ hi]
      simp
    · rw [e₁.injective.extend_apply]
  · refine Fintype.sum_of_injective e₂ e₂.injective _ _ (fun i hi => ?_) fun i => ?_
    · rw [Function.extend_apply' E _ _ hi]
      exact zero_mul _
    · rw [e₂.injective.extend_apply, e₂.injective.extend_apply]

theorem zeroOn_apply {X : Type} [DecidableEq X] (S : Finset X) (x : X → F2) (c : X) :
    zeroOn S x c = if c ∈ S then 0 else x c := by
  by_cases h : c ∈ S
  · rw [ite_eq_left h]; exact piecewise_eq_of_mem _ _ _ h
  · rw [ite_eq_right h]; exact piecewise_eq_of_notMem _ _ _ h

end Pke.LocalGenerators
