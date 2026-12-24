import Shared.Probability.Basic
import Shared.Probability.Fourier.ComplexMean

/-!
# Towers of random quotients, as printed

This is Definition 6.2 clause by clause, with the notions of Section 7.1 that serve to check it. The main theorems use the
variant in `Towers/Basic`, which every such tower gives (`Link`). A joint distribution of two descriptors is given by
the law of the finer one and the law of the coarser one given the finer. A class is named by any of its members.
-/

noncomputable section
namespace OneWayActions.Printed
open Module Matrix
open scoped RightActions
open Fintype (card)

/-- The error `λⱼ = 2 ^ (-c 2ʲ)` of the level `j`, where `c` is the paper's `c_*`. -/
def errorAt (c j : ℕ) : ℝ := 1 / 2 ^ (c * 2 ^ j)

/-- **(Maximal correlation).** Draw `ω'` from `μ'` and then `ω` from `given ω'`, so that `ω` has the law `μ`. The square of their
maximal correlation is at most `ε`. -/
def CorrelationLe {D D' : Type} (μ : Law D) (μ' : Law D') (given : D' → Law D) (ε : ℝ) : Prop :=
  ∀ f : D → ℂ, μ.cex f = 0 → (μ'.ex fun ω' => ‖(given ω').cex f‖ ^ 2) ≤ ε * μ.ex fun ω => ‖f ω‖ ^ 2

section Classes
variable {Ω D : Type} (classes : D → Setoid Ω)

/-- A joint distribution of two descriptors, in which the partition of `ω'` refines that of `ω`. -/
structure Coupled (μ μ' : Law D) (given : D → Law D) : Prop where
  marginal : μ'.bind given = μ
  refines : ∀ ω' ∈ μ'.support, ∀ ω ∈ (given ω').support, classes ω' ≤ classes ω

/-- The probability, for `ω` drawn from `ν`, that `Φ ω` is the class that contains `u`. -/
def share (Φ : D → Law (Option Ω)) (ν : Law D) (u : Ω) : ℝ :=
  ν.ex fun ω => (Φ ω).pr fun vote => ∃ z, vote = some z ∧ classes ω u z

/-- **(Short list).** For every randomized map to classes there are at most `L` positions such that, except with probability
`ε` over `ω'`, every class with the share `θ` given `ω'` contains one of them. -/
def ShortList (μ' : Law D) (given : D → Law D) (θ L ε : ℝ) : Prop :=
  ∀ Φ : D → Law (Option Ω), ∃ Λ : Finset Ω, Λ.card ≤ L ∧
    (μ'.pr fun ω' => ∃ u, θ ≤ share classes Φ (given ω') u ∧ ∀ z ∈ Λ, ¬classes ω' z u) ≤ ε

end Classes

/-- **Definition 6.2.** The group `L` acts from the right on the positions `Ω`. The descriptors of level `j` have the law
`level j`, and `given j j' ω'` is the law of the descriptor of level `j` given the one of level `j'`. -/
structure IsTower (c₀ : ℝ) (c : ℕ) {L Ω D : Type} [Group L] [MulAction Lᵐᵒᵖ Ω] (Cl : Set (Subgroup L)) (J : ℕ)
    (classes : D → Setoid Ω) (level : ℕ → Law D) (given : ℕ → ℕ → D → Law D) : Prop where
  height : 2 ≤ J
  bot_mem : ⊥ ∈ Cl
  invariant : ∀ ω z z' (v : L), classes ω z z' → classes ω (z <• v) (z' <• v)
  coupled : ∀ j j', 1 ≤ j → j < j' → j' ≤ J → Coupled classes (level j) (level j') (given j j')
  universality : ∀ i, 1 ≤ i → i ≤ J → ∀ H ∈ Cl, ∀ (v₀ : L) (z z' : Ω),
    ((level i).pr fun ω => ∃ h ∈ H, classes ω (z <• (h * v₀)) z' ∧ z <• (h * v₀) ≠ z') ≤ errorAt c i
  conditional : ∀ j j', 1 ≤ j → j < j' → j' ≤ J → ∀ ω' ∈ (level j').support, ∀ z z', ¬classes ω' z z' →
    ((given j j' ω').pr fun ω => classes ω z z') ≤ errorAt c j
  correlation : ∀ j j', 1 ≤ j → j < j' → j' ≤ J → CorrelationLe (level j) (level j') (given j j') (errorAt c j')
  shortList : ∀ j j', 1 ≤ j → j < j' → j' ≤ J → ∀ θ : ℝ, 1 / 2 ^ (2 ^ j + 1) ≤ θ →
    ShortList classes (level j') (given j j') θ (24 / θ)
      (c₀ * Real.logb 2 (Nat.card Ω) / θ ^ 4 * errorAt c j' ^ (1 / 3 : ℝ))

/-! ## Uniform subspaces and pieces -/

variable {F : Type} [Field F] [Fintype F]

instance {X : Type} [AddCommGroup X] [Module F X] [Finite X] : Finite (Submodule F X) :=
  Finite.of_injective _ SetLike.coe_injective

/-- A uniform subspace of dimension `r` between `U` and `W`. -/
def between {X : Type} [AddCommGroup X] [Module F X] [Finite X] (U W : Submodule F X) (r : ℕ) : Law (Submodule F X) :=
  (unif (Submodule F X)).cond fun V => U ≤ V ∧ V ≤ W ∧ finrank F V = r

/-- Two functionals, written as vectors, have the same restriction to `B`. -/
def AgreeOn {N : ℕ} (B : Submodule F (Fin N → F)) (u v : Fin N → F) : Prop := ∀ x ∈ B, x ⬝ᵥ u = x ⬝ᵥ v

variable (F) in
/-- A **piece** (Section 7.1), for two levels with the errors `ε` and `ε'`. Since `B ω` has a fixed dimension, to condition on
a uniform `x` in `B ω \ 0` is to condition on `x ∈ B ω`, and given that, `ω'` is conditioned on `x ∈ B ω'`. -/
structure Piece {Ω D : Type} (classes : D → Setoid Ω) (μ μ' : Law D) (given : D → Law D) (ε ε' : ℝ) where
  (N ρ m : ℕ)
  l : Ω → Fin N → F
  B : D → Submodule F (Fin N → F)
  determines : ∀ ω z z', classes ω z z' → AgreeOn (B ω) (l z) (l z')
  dimensions : ρ ≤ m ∧ m ≤ N
  uniform : μ.map B = between ⊥ ⊤ ρ
  uniform' : μ'.map B = between ⊥ ⊤ m
  large : card F ^ 2 / ε ≤ card F ^ ρ
  large' : card F ^ 2 / ε' ≤ card F ^ m
  nested : ∀ ω' ∈ μ'.support, (given ω').map B = between ⊥ (B ω') ρ
  correlation : ∀ x ≠ 0,
    CorrelationLe (μ.cond (x ∈ B ·)) (μ'.cond (x ∈ B ·)) (fun ω' => (given ω').cond (x ∈ B ·)) ε'

end OneWayActions.Printed
