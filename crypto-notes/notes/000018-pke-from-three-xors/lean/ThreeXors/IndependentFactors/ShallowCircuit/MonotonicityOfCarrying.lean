import ThreeXors.IndependentFactors.ShallowCircuit.ProgramsCarryingTables

/-! # Weakening the selection of tables

The remark after Definition 16.19. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Keys

/-- A gate system that implements given windows and pairs also does so with a larger size and weaker security. -/
theorem Carries.mono {X V Car R P : Type} [Fintype X] [Fintype V] [Fintype Car] [Bits R] [Bits P] [Finite P]
    [Nonempty P] {φ : R × (V → F2) → V → P} {win : Car → Finset X} {pair : Car → V × V} {w : Wiring Car}
    {Z Z' s s' : ℕ} {ε ε' : ℝ} (h : Carries φ win pair w Z s ε) (hZ : Z ≤ Z') (hs : s' ≤ s) (hε : ε ≤ ε') :
    Carries φ win pair w Z' s' ε' :=
  let ⟨Ω, fin, ne, make, circ, h⟩ := h
  ⟨Ω, fin, ne, make, fun ω => (circ ω).mono hZ, fun ρ c =>
    let ⟨val, Ξ, fin', ne', κ, val', live, real, ideal, close⟩ := h ρ c
    ⟨val, Ξ, fin', ne', κ, val', live, real, ideal, close.mono hs hε⟩⟩

end Pke.Keys
