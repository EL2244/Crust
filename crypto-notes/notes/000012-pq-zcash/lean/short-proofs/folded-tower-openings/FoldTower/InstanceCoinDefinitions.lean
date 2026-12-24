import FoldTower.TowerDefinitions
/-! Definitions for the instances: coded samples, strata, standard cells. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldTowerTests
open PolyMultLevels
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype F]

/-- Coded samples: the coordinates `i₁, i₂` of sample `p` are `x_p, x_p² + x_p`; the others are read from `ξ`. -/
def Code.coded (c : Code B F) {τ h : ℕ} (i₁ i₂ : Fin c.ν) (x : Fin τ → F) (ξ : c.Pts τ h) : c.Pts τ h :=
  fun p => ((ξ p).1, Function.update (Function.update (ξ p).2 i₁ (x p)) i₂ (x p ^ 2 + x p))

/-- Groups of points; group `g` cuts `X` into `m g` disjoint strata of equal size. -/
structure Strata (X : Type) [Fintype X] (t : ℕ) where
  groups : ℕ
  m : Fin groups → ℕ
  str : ∀ g, Fin (m g) → Finset X
  disj : ∀ g, Pairwise fun s s' => Disjoint (str g s) (str g s')
  size : ∀ g s, #(str g s) * m g = Fintype.card X
  num : Fin t ≃ Σ g, Fin (m g)

/-- One point in each stratum of each group. -/
abbrev Strata.Coin {X : Type} [Fintype X] {t : ℕ} (σ : Strata X t) := ∀ i : Σ g, Fin (σ.m g), σ.str i.1 i.2
def Strata.pts {X : Type} [Fintype X] {t : ℕ} (σ : Strata X t) (q : σ.Coin) (i : Fin t) : X := q (σ.num i)

/-- Entry `I` of a row sits in cell `idx I`; the other cells are zero. -/
noncomputable def cellsOf {k ν : ℕ} (idx : Fin k → Fin ν → Bool) : (Fin k → F) →ₗ[F] Tab ν F where
  toFun g b := ∑ I, if idx I = b then g I else 0
  map_add' g g' := by funext b; simp [← sum_add_distrib, ite_add_ite]
  map_smul' a g := by funext b; simp [mul_sum]
end FoldTowerTests
