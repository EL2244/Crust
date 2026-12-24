import ThreeXors.IndependentFactors.QuadraticGenerator.GeneratorIsPseudorandom

/-! # Weakening the hypotheses of the generator

Two rules for adjusting the numbers in the hypotheses of Definition 21.27. The main theorem needs only the first. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Filter Notions

/-- A secure row scheme is secure against smaller circuits and with a larger advantage. -/
theorem Rows.Holds.mono {X Name Col Mask : Type} [Fintype X] [DecidableEq X] [Fintype Name] [Fintype Col]
    [Fintype Mask] {G : Rows X Name Col Mask} {idx s s' : ℕ} {ε ε' : ℝ} (h : G.Holds idx s ε) (hs : s' ≤ s)
    (hε : ε ≤ ε') : G.Holds idx s' ε' := fun I _ hI E hE =>
  let ⟨Ω, _, _, A, mem, h⟩ := h I hI E hE
  ⟨Ω, inferInstance, inferInstance, A, mem, h.mono hs hε⟩

namespace Quad

/-- A secure skeleton stays secure when the bound on the size of the selecting circuit grows. -/
theorem Supply.mono {Nd X R V P J Jx : Type} [Fintype Nd] [Fintype X] [DecidableEq X] [Bits R] [Fintype V] [Bits P]
    [Finite P] [Nonempty P] [Fintype J] [Fintype Jx] {C : Codes} {σ : System Nd C X} {lam : ℕ}
    {φ : R × (V → F2) → V → P} {v₀ : V} {idx Z Z' s : ℕ} {ε : ℝ} (h : Supply σ J Jx lam φ v₀ idx Z s ε)
    (hZ : Z ≤ Z') : Supply σ J Jx lam φ v₀ idx Z' s ε :=
  { h with carries := h.carries.mono le_rfl hZ le_rfl le_rfl }

end Quad

end Pke.IndependentFactors
