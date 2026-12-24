import FregeModP.Background.Degrees
/-!
# Ranks behave like probabilities

An error function is measured by the rank of multiplication by it. If the equations have solutions and the degree is
large, this rank counts the solutions that suffer the error. Two facts about counting hold even when there are no
solutions: disjoint events cannot all be large, and the union bound.
-/
noncomputable section
namespace FregeModP
open Finset Module LinearMap

section LinearAlgebra
variable {K U M N ι : Type} [Field K] [AddCommGroup U] [Module K U] [Module.Finite K U] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

/-- The map with the larger kernel has the smaller rank. -/
theorem rank_le_of_ker_le (φ : U →ₗ[K] M) (ψ : U →ₗ[K] N) (h : ∀ u, φ u = 0 → ψ u = 0) :
    finrank K (range ψ) ≤ finrank K (range φ) := by
  have kernels : finrank K (ker φ) ≤ finrank K (ker ψ) := Submodule.finrank_mono h
  have := finrank_range_add_finrank_ker φ
  have := finrank_range_add_finrank_ker ψ
  omega

/-- If `φ` determines the direct sum of the maps `ψ i`, its rank is at least the sum of theirs. -/
theorem sum_rank_le [Fintype ι] (φ : (ι → U) →ₗ[K] M) (ψ : ι → U →ₗ[K] N) (h : ∀ u, φ u = 0 → ∀ i, ψ i (u i) = 0) :
    ∑ i, finrank K (range (ψ i)) ≤ finrank K (range φ) := by
  let Ψ : (ι → U) →ₗ[K] ∀ i, range (ψ i) := LinearMap.pi fun i => (ψ i).rangeRestrict ∘ₗ proj i
  have onto : range Ψ = ⊤ := range_eq_top.2 fun y => by
    choose u hu using fun i => (ψ i).surjective_rangeRestrict (y i)
    exact ⟨u, funext hu⟩
  have := rank_le_of_ker_le φ Ψ fun u hu => funext fun i => Subtype.ext (h u hu i)
  rwa [onto, finrank_top, finrank_pi_fintype] at this

/-- If the maps `φ i` together determine `ψ`, its rank is at most the sum of theirs. -/
theorem rank_le_sum (s : Finset ι) (φ : ι → U →ₗ[K] M) (ψ : U →ₗ[K] N) (h : ∀ u, (∀ i ∈ s, φ i u = 0) → ψ u = 0) :
    finrank K (range ψ) ≤ ∑ i ∈ s, finrank K (range (φ i)) := by
  let Φ : U →ₗ[K] ∀ i : s, range (φ i) := LinearMap.pi fun i => (φ i).rangeRestrict
  calc finrank K (range ψ)
      ≤ finrank K (range Φ) :=
        rank_le_of_ker_le Φ ψ fun u hu => h u fun i hi => congrArg Subtype.val (congrFun hu ⟨i, hi⟩)
    _ ≤ finrank K (∀ i : s, range (φ i)) := Submodule.finrank_le _
    _ = _ := by rw [finrank_pi_fintype, sum_coe_sort s fun i => finrank K (range (φ i))]

end LinearAlgebra

namespace Equations
variable {p : ℕ} {Ω ι : Type} (E : Equations p Ω)

/-- Multiplication by `e`, from B_k to the functions modulo I_k'. -/
def mulMap (e : Ω → ZMod p) (k k' : ℕ) : E.B k →ₗ[ZMod p] (Ω → ZMod p) ⧸ E.I k' :=
  (E.I k').mkQ ∘ₗ mulLeft (ZMod p) e ∘ₗ (E.B k).subtype

/-- The rank of the map e : Q_k → Q_k'. -/
def mulRank (e : Ω → ZMod p) (k k' : ℕ) : ℕ := finrank (ZMod p) (range (E.mulMap e k k'))

theorem mulMap_eq_zero {e : Ω → ZMod p} {k k' : ℕ} {f : E.B k} : E.mulMap e k k' f = 0 ↔ e * f ∈ E.I k' :=
  Submodule.Quotient.mk_eq_zero _

theorem rank_eq_mulRank (k k' : ℕ) : E.rank k k' = E.mulRank 1 k k' := by
  have : E.mulMap 1 k k' = (E.I k').mkQ ∘ₗ (E.B k).subtype := LinearMap.ext fun f => by simp [mulMap]
  rw [mulRank, this, range_comp, Submodule.range_subtype, rank]

variable [Fact p.Prime] [Fintype Ω]

/-- **Lemma 7.3.** The ranks of disjoint events add up to at most the dimension. -/
theorem disjoint_events [E.Filtered] [Fintype ι] {j : ℕ} (P : ι → Ω → Prop) (degree : ∀ i, indicator p (P i) ∈ E.B j)
    (disjoint : ∀ i i' ω, P i ω → P i' ω → i = i') (k : ℕ) :
    ∑ i, E.mulRank (indicator p (P i)) k (k + 2 * j) ≤ E.dim (k + j) := by
  -- The map (f_i) ↦ ∑ e_i f_i goes into a single copy of Q_(k+j).
  let φ : (ι → E.B k) →ₗ[ZMod p] _ := ∑ i, E.mulMap (indicator p (P i)) k (k + j) ∘ₗ proj i
  have apply_φ (f) : φ f = (E.I (k + j)).mkQ (∑ i, indicator p (P i) * f i) := by
    rw [map_sum]
    exact LinearMap.sum_apply ..
  refine (sum_rank_le φ _ fun f zero i => ?_).trans (Submodule.finrank_mono ?_)
  -- Multiplying the sum by e_i erases all its terms but one.
  · rw [apply_φ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at zero
    refine E.mulMap_eq_zero.2 (mem_of_eq (E.mul_test (degree i) zero (by omega)) ?_)
    simp only [mul_sum, ← mul_assoc, ← indicator_and]
    rw [Fintype.sum_eq_single i fun i' ne => by
      rw [indicator_eq_zero fun ω h => ne (disjoint i' i ω h.2 h.1), zero_mul]]
    simp only [and_self]
  · rintro _ ⟨f, rfl⟩
    rw [apply_φ]
    exact Submodule.mem_map_of_mem (sum_mem fun i _ => E.mul_mem (degree i) (f i).2 (by omega))

/-- **The union bound.** If a function that all the errors annihilate is itself zero in degree `k''`, then
ρ(k, k'') is at most the sum of the ranks of the errors. -/
theorem union_bound (s : Finset ι) (e : ι → Ω → ZMod p) {k k' k'' : ℕ}
    (h : ∀ f ∈ E.B k, (∀ i ∈ s, e i * f ∈ E.I k') → f ∈ E.I k'') : E.rank k k'' ≤ ∑ i ∈ s, E.mulRank (e i) k k' := by
  rw [rank_eq_mulRank]
  refine rank_le_sum s _ _ fun f zero => E.mulMap_eq_zero.2 ?_
  rw [one_mul]
  exact h f f.2 fun i hi => E.mulMap_eq_zero.1 (zero i hi)

end Equations
end FregeModP
