import OptimalRounds.General.Transition

/-! # Nothing changes when the blocks are written in another way -/

noncomputable section
namespace OptimalRounds
open Equiv Finset Function AESIndependence

variable {V V' : Type} [Fintype V] [Fintype V'] [AddCommGroup V] [AddCommGroup V'] {R : Perm V} {R' : Perm V'}
  {t r : ℕ} {ε : ℝ} (φ : V ≃+ V') (same : ∀ x, R' (φ x) = φ (R x))
include same

theorem sends_relabel (x y : Fin t → V) : sends (iterated R' r) (φ ∘ x) (φ ∘ y) = sends (iterated R r) x y := by
  have commutes (keys : Fin (r + 1) → V) (v : V) :
      keyAlternating (fun _ => R') r (φ ∘ keys) (φ v) = φ (keyAlternating (fun _ => R) r keys v) := by
    induction r with
    | zero => exact (map_add φ _ _).symm
    | succ r ih =>
      simp only [keyAlternating, Perm.mul_apply, addKey_apply, map_add, ← same, ← ih]
      rfl
  simp only [sends, withRandomKeys, pr_law]
  rw [← pr_unif_comp (law_bijective (φ.bijective.comp_left (α := Fin (r + 1))))]
  simp only [comp_apply, commutes, φ.injective.eq_iff]

theorem separation_relabel (h : SeparationAtMost (iterated R' r) t ε) : SeparationAtMost (iterated R r) t ε := by
  rw [separationAtMost_iff, p₀] at h ⊢
  intro x y hx hy
  rw [← sends_relabel φ same, Fintype.card_congr φ.toEquiv]
  exact h _ _ (φ.injective.comp hx) (φ.injective.comp hy)

theorem shrinksBias_relabel (h : ShrinksBias (iterated R' r) t ε) : ShrinksBias (iterated R r) t ε := fun f hf => by
  have sums (g : (Fin t → V') → ℝ) : ∑ x, g x = ∑ x : Fin t → V, g (φ ∘ x) :=
    ((φ.bijective.comp_left (α := Fin t)).sum_comp g).symm
  have back (x : Fin t → V) : φ.symm ∘ φ ∘ x = x := funext fun _ => φ.symm_apply_apply _
  have bound := h (fun x => f (φ.symm ∘ x))
    ⟨fun x hx => hf.1 _ (mt Injective.of_comp hx), by simpa only [sums, back] using hf.2⟩
  simpa only [transition, sums, back, sends_relabel φ same] using bound

end OptimalRounds
