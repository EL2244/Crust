import PolyMultipliers.OneRowTest
import PolyMultipliers.GeneratorBounds
/-! Uniform long multipliers. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace PolyMultLevels
variable {B W : Type} [Field B] [Fintype W] {Dom : Finset B} {As k r : ℕ}

lemma spread_uniform [Fintype B] (ν : ℕ) :
    SpreadBound B (fun (χ : W → Fin (r + 1) → B) (_ : Fin 1) i => poly (χ i))
      (fun j : Fin (r + 1) => (X : B[X]) ^ (j : ℕ)) (fun _ => ()) 1 ν ((1 / Fintype.card B) ^ ν) := by
  have := bound_uniform (B := B) (K := B) (W := W) (s := 1) (Y := univ) (ν := ν) (ς := 1)
    (Xb := fun j : Fin (r + 1) => (X : B[X]) ^ (j : ℕ)) (cls := fun _ => ()) univ_nonempty
  refine SpreadBound.of_equiv ⟨fun c p => ⟨c p.2 p.1.2, mem_univ _⟩, fun y i j => (y ((0, j), i)).1,
    fun _ => rfl, fun y => by funext ⟨⟨a, j⟩, i⟩; rw [Subsingleton.elim a 0]⟩ this (fun _ => ?_) (by simp)
  funext a i
  simp [mult, poly]

theorem uniform_low [Fintype B] {δ : ℕ} (ν₀ : ℕ) (hk : 1 ≤ k) (hA : k + r + δ + (r + 1) ≤ As)
    (U₀ : Fin 1 → Unit → Dom → B) (U : W → Unit → Dom → B) (hU : Shift U₀ U r δ) :
    Pr (fun χ : W → Fin (r + 1) → B => ¬ ForAllResponses (k + r) As U₀ U (fun _ i => poly (χ i))
      (CommonDenom k ν₀ U)) ≤ bin #Dom As (k + r) (r + 1) * (1 / Fintype.card B) ^ (r + 1) +
      ∑ ν ∈ Icc (ν₀ + 1) r, (1 / Fintype.card B) ^ ν * minCount Dom As (k + r) k ν := by
  have hX : IsBasis fun j : Fin (r + 1) => (X : B[X]) ^ (j : ℕ) :=
    isBasis_graded (fun j => degree_X_pow j) _
  have h1 := counts_spread (r := r) (As := As) (δ := δ) (U₀ := U₀) (U := U) hk (by omega) le_rfl hX
    (fun χ _ i => poly_degree _) (fun ν _ => spread_uniform ν) (by omega) (by omega)
    (Or.inl ((coprime_one hX).nested hX)) hU fun h => absurd h (by omega)
  have h2 := h1.low (by omega) ν₀
  rw [epsLong, Nat.sub_self, range_zero, sum_empty, add_zero] at h2
  exact h2
end PolyMultLevels
