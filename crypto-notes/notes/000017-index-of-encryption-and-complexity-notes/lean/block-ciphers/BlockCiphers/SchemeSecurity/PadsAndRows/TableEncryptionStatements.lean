import ThreeXors.IndependentFactors.ShallowCircuit.ProgramsCarryingTables
import Foundations.Program.Closure

/-! Two statements say that a pseudorandom function with a small branching program encrypts tables under pairs of
labels (`Carries`). In `CarryProgramsStatement` the decrypting circuit has no scalar gates. In
`CarryLevelsStatement` it has few layers, provided the function is a sum of short products whose factors each read
few bits of information about the argument. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Keys

/-- The case without scalar gates. The key, the arguments and the programs are bounded by `y`, all sets by `Z`. -/
def CarryProgramsStatement : Prop :=
  ∃ k, ∀ {X V Car R : Type} [Fintype X] [Fintype V] [Fintype Car] [Bits R] {lam a B B' e y Z s s' : ℕ} {ε : ℝ}
    {φ : R × (V → F2) → V → Pke.V lam} {G : Pke.V lam → Pke.V a → F2} (win : Car → Finset X) (pair : Car → V × V),
    HasProgs φ B' → HasProg (fun p : Pke.V lam × Pke.V a => G p.1 p.2) B → Pseudorandom s ε G →
    Fintype.card Car ≤ 2 ^ e → e + Fintype.card X + 3 ≤ a → lam + a + B + B' + 2 ≤ y →
    2 ^ Fintype.card X + Fintype.card Car + Fintype.card V + len R + y ≤ Z → 3 * s' + 1 ≤ s →
    ∃ w : Wiring Car, (∀ γ, w.item γ ≠ none) ∧ Fintype.card w.Gate ≤ Fintype.card Car * (y ^ 3 + 2) ^ 2 ∧
      Carries φ win pair w (Z ^ k) s' (Fintype.card V * ε)

/-- The case of few levels, for a function that is a sum over `2 ^ h` names of products of `t` factors, where
every factor reads `u` bits of information about the argument. -/
def CarryLevelsStatement : Prop :=
  ∃ k, ∀ {X V Car R : Type} [Fintype X] [Fintype V] [Fintype Car] [Bits R] {lam a B B' e y d h t u Z s s' : ℕ} {ε : ℝ}
    {φ : R × (V → F2) → V → Pke.V lam} {G : Pke.V lam → Pke.V a → F2} (win : Car → Finset X) (pair : Car → V × V)
    {view : Fin t → Pke.V a → Pke.V u} {χ : Pke.V h → Fin t → Pke.V u → Pke.V lam → F2},
    HasProgs φ B' → HasProg (fun p : Pke.V lam × Pke.V a => G p.1 p.2) B → Pseudorandom s ε G →
    (∀ k x, G k x = ∑ ν, ∏ j, χ ν j (view j x) k) →
    Fintype.card Car ≤ 2 ^ e → Fintype.card V ^ 2 * (2 ^ (h + u) * t) ≤ 2 ^ e → e + Fintype.card X + 3 ≤ a →
    lam + a + B + B' + 2 ≤ y → y ^ 3 ≤ 2 ^ d →
    2 ^ Fintype.card X + Fintype.card Car + Fintype.card V + len R + y + 2 ^ (h + u) + t + d ≤ Z →
    3 * (s' + Z ^ k) + 1 ≤ s →
    ∃ w : Wiring Car, (∀ γ, w.rank γ < d + t) ∧
      Fintype.card w.Gate ≤ (Fintype.card Car + Fintype.card V ^ 2 * d * (y ^ 3 + 1) ^ 3) * (2 ^ (h + u) * t) ∧
      Carries φ win pair w (Z ^ k) s' ((Fintype.card V + 4 * Fintype.card V ^ 2) * ε)

end Pke.Keys
