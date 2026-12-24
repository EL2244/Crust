import RandomShortening.Runs
import RandomShortening.Predictors

/-!
# Towers (Section 9)

A tower is what is left of a chain of runs during which the list did not grow. It has a space for each layer and a set of
maps from each layer to the next. Layer `0` is the largest. Whichever maps are chosen, a row has at most `f` bits at
every layer; and there are about `2 ^ (h K)` maps to choose from in dimension `K`. The maps are *crowded* if `h` is nearly
as large as `f`.
-/

noncomputable section

namespace RandomShortening

open Finset Module Submodule

variable {F : Type} [Field F] {K ω : ℕ}

/-- The number of runs in a tower. -/
def Params.m (p : Params F) : ℕ := p.ℓ + 4

open Classical in
/-- The maps of `Ψ` that agree with `ψ₀` modulo `U`. -/
def agreeing (Ψ : Finset (Map F K ω)) (ψ₀ : Map F K ω) (U : Submodule F (Fin ω → F)) : Finset (Map F K ω) :=
  {ψ ∈ Ψ | ∀ x, ψ x - ψ₀ x ∈ U}

/-- The maps are many, and their differences have large rank. Modulo a small subspace they keep `h` bits per dimension,
and even modulo a subspace with `39/40` of the dimension they keep `s`. -/
structure Spread (p : Params F) (h s : ℝ) (Ψ : Finset (Map F K ω)) : Prop where
  nonempty : Ψ.Nonempty
  modulo_small : ∀ ψ₀ (U : Submodule F (Fin ω → F)), finrank F U * p.D ^ 4 ≤ ω →
    #(agreeing Ψ ψ₀ U) * (2 : ℝ) ^ (h * K) ≤ #Ψ
  modulo_large : ∀ ψ₀ (U : Submodule F (Fin ω → F)), ω ≤ 40 * codim U →
    #(agreeing Ψ ψ₀ U) * (2 : ℝ) ^ (s * K) ≤ #Ψ

/-- A tower with layers `0, …, m`, excess `e`, a fraction `δ` of blanks, labels of `f` bits, and spread maps. -/
structure Tower (p : Params F) (e : ℕ) (δ f h s : ℝ) where
  dim : ℕ → ℕ
  /-- The distributions that a row can have at each layer. -/
  rows : ∀ j, Set (Law (Fin (dim j) → F))
  maps : ∀ j, Finset (Map F (dim j) (dim (j + 1)))
  list : ∀ j, Finset (Fin (dim j) → F)
  Θ : ∀ j, Submodule F (Fin (dim j) → F)
  top : (rows 0).Nonempty
  /-- A random map, with any distribution at all, takes the rows of one layer to those of the next. -/
  feeds : ∀ j < p.m, ∀ ν ∈ rows j, ∀ μ : Law (Map F (dim j) (dim (j + 1))), μ.support ⊆ maps j →
    (μ.bind fun ψ => ν.map ψ) ∈ rows (j + 1)
  onto : ∀ j < p.m, ∀ ψ ∈ maps j, Function.Surjective ψ
  spread : ∀ j < p.m, Spread p h s (maps j)
  short : ∀ j ≤ p.m, #(list j) ≤ 2 ^ p.D
  excess : ∀ j ≤ p.m, finrank F (Θ j) ≤ e
  flat : ∀ j ≤ p.m, ∀ ν ∈ rows j, Flat F p.β ν
  misses : ∀ j ≤ p.m, ∀ ν ∈ rows j, ν.pr (· ∉ list j) ≤ δ
  entropy : ∀ j ≤ p.m, ∀ ν ∈ rows j, (ν.map (label (list j) (Θ j))).entropy ≤ f

end RandomShortening
