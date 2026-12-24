import Choiceless.Grid
import Choiceless.Systems.Size
/-!
# The linear systems

Lemmas 5.3 and 5.5. The system `𝔏_c` of `Construction.lean` expresses that `c` is the boundary of a 1-chain. Repeating
each unknown for every labeling of the faces at its edge does not affect solvability, but it lets the whole group `H`
act by isomorphisms. The folder `Systems` has the action, the two sides of an equation, and the sizes.
-/
namespace Choiceless
noncomputable section

variable {p m : ℕ} [NeZero p]

/-! ## Solvability -/

/-- **Lemma 5.3.** The system `𝔏_c` is solvable if and only if the coefficients of `c` sum to zero. -/
theorem solvable_iff (c : C₀ p m) : (system c).Solvable ↔ ∑ v, c v = 0 := by
  rw [LinearSystem.solvable_def, ← exists_boundary_iff]
  constructor
  -- By the equations `⟨v, 0, 0⟩`, the values `-X⟨e, 0, 0⟩` form a chain with boundary `c`.
  · rintro ⟨X, solves⟩
    refine ⟨-fun e => X ⟨e, restrict _ 0 0⟩, funext fun v => ?_⟩
    have h := solves ⟨v, restrict _ 0 0⟩
    rw [lhs_restrict, rhs_restrict] at h
    simp [h]
  -- If `c = ∂φ`, then `X⟨e, r, z⟩ = zₑ - φₑ` is a solution.
  · rintro ⟨φ, rfl⟩
    refine ⟨fun u => u.2.2 ⟨u.1, Finset.Subset.refl _⟩ - φ u.1, fun ⟨v, x⟩ => ?_⟩
    obtain ⟨r, z, rfl⟩ := restrict_surjective x
    rw [lhs_restrict, rhs_restrict]
    exact congrFun (map_sub ∂₁ z φ) v

theorem untwisted_solvable : (untwisted p m).Solvable := (solvable_iff 0).2 (by simp)

theorem twisted_unsolvable [Fact (1 < p)] : ¬(twisted p m).Solvable := (solvable_iff _).not.2 (by simp)

/-! ## The systems form a grid family -/

variable (g : H p m) (c c' : C₀ p m)

/-- The group preserves the coefficients, which do not depend on `c`. -/
theorem coeff_smul (q : Equation p m) (u : Unknown p m) : (system c').coeff (g • q) (g • u) = (system c).coeff q u := by
  obtain ⟨v, x⟩ := q
  obtain ⟨e, y⟩ := u
  obtain ⟨r, z, rfl⟩ := restrict_surjective x
  rw [Sigma.smul_mk, Sigma.smul_mk, smul_restrict, coeff_restrict, coeff_restrict]
  simp only [← smul_restrict, smul_left_cancel_iff]

/-- The triple `(a, b, φ)` takes the right-hand sides of `𝔏_c` to those of `𝔏_{c + ∂φ}`, because `∂∂ = 0`. -/
theorem rhs_smul (q : Equation p m) : (system (c + ∂₁ g.φ)).rhs (g • q) = (system c).rhs q := by
  obtain ⟨v, x⟩ := q
  obtain ⟨r, z, rfl⟩ := restrict_surjective x
  rw [Sigma.smul_mk, smul_restrict, rhs_restrict, rhs_restrict]
  simp

/-- **Lemma 5.5.** The structures `𝔏_c` form a grid family. -/
def systems (p m : ℕ) [NeZero p] [NeZero m] : GridFamily p m (linear p) (Unknown p m ⊕ Equation p m) where
  rel c := (system c).toStructure.rel
  equivariance g c
    | .rhs γ, x => (MulAction.surjective g).exists.trans <| exists_congr fun q =>
      and_congr (by rw [← Sum.smul_inr, smul_left_cancel_iff]) (by rw [rhs_smul])
    | .coeff γ, x => (MulAction.surjective g).exists.trans <| exists_congr fun q =>
      (MulAction.surjective g).exists.trans <| exists_congr fun u => by
        rw [← Sum.smul_inr, ← Sum.smul_inl, smul_left_cancel_iff, smul_left_cancel_iff, coeff_smul g c]
  locality c c' v same
    | .rhs γ, x, away => exists_congr fun q => and_congr_right fun hx => by
      have : q.1 ≠ v := by rintro rfl; exact away 0 (hx ▸ Finset.mem_singleton_self _)
      simp only [same q.1 this]
    | .coeff γ, x, _ => Iff.rfl

/-- They remain a grid family if the cells are put in order, because the group preserves each set `A_σ`. -/
def locatedSystems (p m : ℕ) [NeZero p] [NeZero m] (number : Edge m ⊕ Vertex m → ℕ) :
    GridFamily p m (linearWithOrder p) (Unknown p m ⊕ Equation p m) where
  rel c := (located number c).rel
  equivariance g c
    | .inl R, x => (systems p m).equivariance g c R x
    | .inr .le, x => by
      have same : ∀ y : Unknown p m ⊕ Equation p m, place (g • y) = place y := by rintro (_ | _) <;> rfl
      exact .of_eq (congrArg₂ (number · ≤ number ·) (same _) (same _))
  locality c c' v same
    | .inl R, x, away => (systems p m).locality c c' v same R x away
    | .inr .le, _, _ => Iff.rfl

end
end Choiceless
