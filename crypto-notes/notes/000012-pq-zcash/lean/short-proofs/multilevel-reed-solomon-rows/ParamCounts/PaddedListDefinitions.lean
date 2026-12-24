import PolyMultipliers.OracleProofDefinitions
/-! Definitions for the list lemma with a padded length. -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace SeedParamCount

/-- `Fr(d, a)`: the tuples `P / (D m')`, `m' = m_ζ'(σ)` for some `ζ' ∈ Z`, `deg D ≤ d`, `deg P < k₁ + d`,
with `D m' U = P` on `a` points. -/
def Fr {B F I W : Type} [Field B] [Field F] [Algebra B F] [Fintype I] {μ : ℕ} {Dom : Finset B}
    (σ : Split B B I μ) (Z : Finset F) (k₁ d a : ℕ) (U : W → Dom → B) : Set (W → RatFunc B) :=
  {φ | ∃ ζ ∈ Z, ∃ (S : Finset Dom) (D : B[X]) (P : W → B[X]), a ≤ #S ∧
    Frac k₁ d S (fun i x => ev (aeval σ.sg (minpoly B ζ)) x * U i x) D P ∧
    φ = fun i => rat (P i) / rat (aeval σ.sg (minpoly B ζ) * D)}

/-- As `OneRow`, with padding: `k₁ = k + δ` for a raised `k ≤ μ (H + s)`; heights rise by `s`. -/
structure PadRow (F I W Ch : Type) {B : Type} [Field B] [Field F] [Algebra B F] [Fintype I] [Fintype W]
    [Fintype Ch] (Dom : Finset B) (H : ℕ) where
  (μ k s t d As ℒ : ℕ)
  (εz ε : ℝ≥0)
  σ : Split B B I μ
  z : Ch → W → B[X]
  Z : Finset F
  pr : Projection B H
  sol : Solver (k + finrank B F * μ) d Dom W Unit
  hz : ∀ χ i, (z χ i).natDegree ≤ t
  hd : d ≤ t
  hk : k ≤ μ * (H + s)
  hA : k + t + 2 * (finrank B F * μ) + d ≤ As
  hℒ : pack Dom As (k + 2 * (finrank B F * μ + d)) ≤ ℒ
  hC : ∀ (U₀ : Fin 1 → Unit → Dom → B) (U : W → Unit → Dom → B), Shift U₀ U t (finrank B F * μ) →
    Pr (fun χ => ¬ ForAllResponses (k + finrank B F * μ + t) As U₀ U (fun _ => z χ)
      (CommonDenom (k + finrank B F * μ) d U)) ≤ εz
  hZ : ∀ ζ ∈ Z, IsGenerator B ζ ∧ ζ ∉ Set.range (algebraMap B F)
  hε : ℒ * (((H + (finrank B F + s) + d - 1 : ℕ) : ℝ) / #Z) + εz ≤ ε

variable {B F I W Ch St O : Type} [Field B] [Field F] [Algebra B F] [Fintype I] [Fintype W] [Fintype Ch]
  {Dom : Finset B} {H : ℕ} (lv : PadRow F I W Ch Dom H)

/-- The row that is handed down: degree below `N₁`. -/
abbrev PadRow.Row : Type := degreeLT B (lv.k + finrank B F * lv.μ + lv.t)

/-- The checks without points, for the column weights `y''`: `h ∈ 𝒞` and `Φ(G) = h(ζ)`. -/
def PadRow.eqs (y'' : O → I → F) (Adm : O → Set F[X]) (p : Late St W O F Ch Dom) (G : lv.Row) : Prop :=
  (p.ζ ∈ lv.Z ∧ p.h ∈ Adm p.out) ∧ ∑ u, y'' p.out u * aeval p.ζ (lv.σ.cmp G u) = p.h.eval p.ζ

/-- The point test `G(x) = ψ·U(x)`, `ψ_i = [y'_i](σ) + m z_i`. -/
def PadRow.pass (y' : O → W → F) (p : Late St W O F Ch Dom) (G : lv.Row) (x : Dom) : Prop :=
  ev G.1 x = ∑ i, ev (aeval lv.σ.sg (rep B p.ζ (y' p.out i)) +
    aeval lv.σ.sg (minpoly B p.ζ) * lv.z p.χ i) x * p.U i x

/-- Solve `D m U = P` on the passing points and read the table off `P / (D m)`. -/
noncomputable def PadRow.solve (y' : O → W → F) (p : Late St W O F Ch Dom) (G : lv.Row) :
    Table B (W × I) H := fun j =>
  lv.pr.pr (lv.σ.cmpRat (lv.sol.fracs (fun i _ x => ev (aeval lv.σ.sg (minpoly B p.ζ)) x * p.U i x)
    {x | lv.pass y' p G x} (j.1, ()) / rat (aeval lv.σ.sg (minpoly B p.ζ))) j.2)

end SeedParamCount
