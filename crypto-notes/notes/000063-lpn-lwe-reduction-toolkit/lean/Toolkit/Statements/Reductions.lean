import Toolkit.Definitions.Reductions
/-! # Statements of Section 3: problems and reductions -/
namespace Toolkit

/-- What a reduction is for. If no solver of cost `k T + c` has advantage above `ε` on the source, then no solver of cost
`T` has advantage above `bound ε` on the target. -/
def HardnessTransfers : Prop :=
  ∀ (B : Operations) (X Y X' Y' : Type) [Layout X] [Layout Y] [Layout X'] [Layout Y']
    (source : (X' → Law Y') → ℝ) (target : (X → Law Y) → ℝ) (N k c T : ℕ) (bound : ℝ → ℝ) (ε : ℝ),
    Reduces B source target N k c bound → Hard B source (k * T + c) ε → Hard B target T (bound ε)

/-- A composition of reductions is a reduction with the composed bound. -/
def ReductionsCompose : Prop :=
  ∀ (B : Operations) (X Y X' Y' X'' Y'' : Type) [Layout X] [Layout Y] [Layout X'] [Layout Y'] [Layout X''] [Layout Y'']
    (P : (X → Law Y) → ℝ) (P' : (X' → Law Y') → ℝ) (P'' : (X'' → Law Y'') → ℝ) (N k c N' k' c' : ℕ) (f f' : ℝ → ℝ),
    Reduces B P P' N k c f → Reduces B P' P'' N' k' c' f' →
    Reduces B P P'' (programs := N * N') (calls := k * k') (steps := k * c' + c) (bound := fun ε => f' (f ε))

/-- The local rings to keep in mind: a field of `ρ` elements, and the integers modulo a power of the prime `ρ`. -/
def LocalRings : Prop :=
  (∀ (F : Type) [Field F] [Fintype F], LocalWithResidue F (Fintype.card F)) ∧
  ∀ q ρ, PrimePower q ρ → LocalWithResidue (ZMod q) ρ

/-- **Equation (3.1).** Over a local ring, `n + g` uniform vectors span `R ^ n` with probability `π_ρ(n, g)`. This is never
small, and the `g` spare vectors bring it exponentially close to `1`. -/
def SpanProbability : Prop :=
  ∀ (R : Type) [CommRing R] [Finite R] (ρ n g : ℕ), LocalWithResidue R ρ →
    (unif (Fin (n + g) → Fin n → R)).pr (fun v => Submodule.span R (Set.range v) = ⊤) = spanProbability ρ n g ∧
    max (2 / 7) (1 - (ρ : ℝ)⁻¹ ^ g / (ρ - 1)) ≤ spanProbability ρ n g

end Toolkit
