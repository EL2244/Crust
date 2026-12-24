import RandomizedEncodings.Labels.Definitions

/-! # From a representation over a field to one over bits

An identity `B Δ A = v • 1` with matrices over a field of `2 ^ k` elements gives a representation over `F₂` of each bit
of `v`, with `k²` symbols for each entry of `Δ`. The symbols do not depend on `A`, `B` or `v`. -/

noncomputable section

namespace RandomizedEncodings.PowerFilter

open Complexity Finset

variable {F K Y Ω Row : Type} [Field F] [Field K] [Algebra F K] [Fintype Ω] [Fintype Row] [DecidableEq Row] {k r : ℕ}

theorem represents_of_entries {q : Ω → Y → F2} {v : Y → F2} (A : Ω → Row → F2) (B : Row → Ω → F2)
    (hr : Fintype.card Ω ≤ r * Fintype.card Row)
    (h : ∀ y σ τ, ∑ ω, B σ ω * q ω y * A ω τ = if σ = τ then v y else 0) : Represents q r v := by
  let row := (Fintype.equivFin Row).symm
  refine ⟨_, .of fun ω τ => A ω (row τ), .of fun σ ω => B (row σ) ω, hr, fun y => ?_⟩
  ext σ τ
  rw [Matrix.mul_apply]
  simp [h, Matrix.one_apply]

theorem represents_of_field [Module F2 F] (e : Module.Basis (Fin k) F2 F) {Δ : Ω → Y → K} {v : Y → K} (A : Ω → Row → F)
    (B : Row → Ω → F) (hr : Fintype.card Ω ≤ r * Fintype.card Row)
    (h : ∀ y σ τ, ∑ ω, (B σ ω * A ω τ) • Δ ω y = if σ = τ then v y else 0) (χ : K →+ F2) (γ : F) :
    Represents (fun (ω : Ω × Fin k × Fin k) y => χ (e ω.2.2 • Δ ω.1 y)) (r * (k * k)) fun y => χ (γ • v y) := by
  let c := e.repr
  have expand (a : F) (u : K) : ∑ ι, c a ι * χ (e ι • u) = χ (a • u) := by
    have := congrArg (χ.comp ((smulAddHom F K).flip u)) (e.sum_repr a)
    simp only [map_sum, ZMod.map_smul] at this
    exact this
  refine represents_of_entries (fun ω τ => c (γ * A ω.1 τ) ω.2.1) (fun σ ω => c (e ω.2.1 * B σ ω.1) ω.2.2) ?_
    fun y σ τ => ?_
  · simp only [Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ hr).trans_eq (mul_right_comm _ _ _)
  have entry (ω : Ω) : ∑ ι', ∑ ι, c (e ι' * B σ ω) ι * χ (e ι • Δ ω y) * c (γ * A ω τ) ι' =
      χ (γ • (B σ ω * A ω τ) • Δ ω y) := by
    rw [show γ • (B σ ω * A ω τ) • Δ ω y = (γ * A ω τ) • B σ ω • Δ ω y by simp only [smul_smul]; congr 1; ring,
      ← expand (γ * A ω τ)]
    exact sum_congr rfl fun ι' _ => by rw [← sum_mul, expand, mul_smul, mul_comm]
  simp only [Fintype.sum_prod_type, entry]
  rw [← map_sum, ← smul_sum, h]
  split_ifs <;> simp

end RandomizedEncodings.PowerFilter
