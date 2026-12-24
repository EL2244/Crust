import Tanner.Hypergraph
import Shared.Algebra.Fields.Basic

/-!
# Steps of square zero

Because `N² = 0`, the matrices `1 + t N` multiply by adding their parameters. A twist divides `q`, so it is a power of
the characteristic, and the same holds for the twisted steps.
-/

namespace Tanner
open Finset Hypergraph

variable {F G : Type} [Field F] [Group G] {s : ℕ} {U : Fin s → F → G}

theorem one_add_smul_mul {R A : Type} [CommRing R] [Ring A] [Algebra R A] {N : A} (hN : N * N = 0) (t t' : R) :
    (1 + t • N) * (1 + t' • N) = 1 + (t + t') • N := by
  simp [mul_add, add_mul, hN, add_smul, add_assoc]

/-- The `Nᵢ` may lie in any finite algebra, since that is an algebra of matrices. -/
theorem IsSquareZero.of_algebra {A : Type} [Ring A] [Algebra F A] [Finite A] (ρ : G →* A) (N : Fin s → A)
    (hρ : Function.Injective ρ) (hN : ∀ i, N i * N i = 0) (hU : ∀ i t, ρ (U i t) = 1 + t • N i) :
    IsSquareZero U := by
  let toMatrix := Algebra.leftMulMatrix (Module.finBasis F A)
  refine ⟨_, toMatrix.toRingHom.toMonoidHom.comp ρ, fun i => toMatrix (N i),
    (Algebra.leftMulMatrix_injective _).comp hρ, fun i => by rw [← map_mul, hN, map_zero], fun i t => ?_⟩
  show toMatrix (ρ (U i t)) = _
  rw [hU, map_add, map_one, map_smul]

theorem IsSquareZero.map_add (hU : IsSquareZero U) (i : Fin s) (t t' : F) : U i (t + t') = U i t * U i t' := by
  obtain ⟨n, ρ, N, hρ, hN, hU⟩ := hU
  exact hρ (by rw [map_mul, hU, hU, hU, one_add_smul_mul (hN i)])

variable [Fintype F]

/-- A divisor of `q` is a power of the characteristic, so raising to it is additive. -/
theorem add_pow_of_dvd_card {R : Type} [CommRing R] [Algebra F R] {r : ℕ} (hr : r ∣ Fintype.card F) (x y : R) :
    (x + y) ^ r = x ^ r + y ^ r := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  obtain ⟨p, _, n, hp, hq⟩ := FiniteField.card' F
  obtain ⟨k, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 (hq ▸ hr)
  have := Fact.mk hp
  have := charP_of_injective_algebraMap (algebraMap F R).injective p
  exact add_pow_char_pow ..

omit [Field F] in
theorem twist_dvd {h : Fin s → ℕ} (hq : ∏ i, h i = Fintype.card F) (i : Fin s) : twist h i ∣ Fintype.card F :=
  hq ▸ ⟨_, (prod_filter_mul_prod_filter_not univ (i < ·) h).symm⟩

theorem IsSquareZero.isAdditive (hU : IsSquareZero U) {h : Fin s → ℕ} (hq : ∏ i, h i = Fintype.card F) (Ω : Type)
    [MulAction Gᵐᵒᵖ Ω] : (ofAction (twisted h U) Ω).IsAdditive :=
  isAdditive_ofAction fun i t t' => by simp only [twisted, add_pow_of_dvd_card (twist_dvd hq i), hU.map_add]

theorem IsSquareZero.finite (hU : IsSquareZero U) : Finite G :=
  let ⟨_, ρ, _, hρ, _⟩ := hU
  .of_injective ρ hρ

end Tanner
