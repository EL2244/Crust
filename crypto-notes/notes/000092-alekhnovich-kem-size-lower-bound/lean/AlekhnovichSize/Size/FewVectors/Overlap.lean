import AlekhnovichSize.Definitions
import AlekhnovichSize.Background.Sparse
import Shared.Probability.Concentration.WithoutReplacement

/-! # How often a sparse vector meets a given set -/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography Finset Real Cube

/-- `θ`, the average number of positions in which an error vector of the recipient's meets one of the sender's. -/
def Exchange.overlap (P : Exchange) : ℝ := P.tA * P.tB / P.n

namespace FewVectors
variable {n t ℓ : ℕ}

/-- The number of ones of `f` in the set `U`. -/
def hits (U : Finset (Fin n)) (f : Str n) : ℕ := #{ν ∈ U | f ν = 1}

theorem hits_mono {U V : Finset (Fin n)} (h : U ⊆ V) (f : Str n) : hits U f ≤ hits V f :=
  card_le_card (filter_subset_filter _ h)

theorem hits_add_hits_compl (U : Finset (Fin n)) (f : Str n) : hits U f + hits Uᶜ f = hammingNorm f := by
  simp only [hits, ← card_ones, ones, card_filter, sum_add_sum_compl]

/-- The Chernoff bounds apply to the hits of a vector of fixed weight. -/
theorem subPoisson_hits (pos : 0 < n) (le : t ≤ n) (U : Finset (Fin n)) :
    (fixedWeight n t).SubPoisson (fun f => hits U f) (#U * (t / n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, pos⟩⟩
  have h := subPoisson_subset_count (subsets_nonempty le) (· ∈ U)
  rw [← fixedWeight_map_ones le, pr_unif_mem, Fintype.card_fin, mul_div_left_comm] at h
  have same (f : Str n) : {ν ∈ ones f | ν ∈ U} = {ν ∈ U | f ν = 1} := by ext; simp [and_comm]
  simpa only [Law.SubPoisson, Law.ex_map, same, hits] using h

/-- The positions at which some vector of the list has a one. -/
def covered (e : Fin ℓ → Str n) : Finset (Fin n) := univ.biUnion fun i => ones (e i)

theorem mem_covered {e : Fin ℓ → Str n} {ν : Fin n} : ν ∈ covered e ↔ ∃ i, e i ν = 1 := by simp [covered]

theorem card_covered_le {e : Fin ℓ → Str n} (weight : ∀ i, hammingNorm (e i) = t) : (#(covered e) : ℝ) ≤ ℓ * t := by
  exact_mod_cast card_biUnion_le.trans (by simp [card_ones, weight])

theorem weight_of_mem_support (le : t ≤ n) {e : Fin ℓ → Str n} (h : e ∈ ((fixedWeight n t).iid (Fin ℓ)).support) (i : Fin ℓ) :
    hammingNorm (e i) = t :=
  (mem_support_fixedWeight le).1 (Law.mem_support_pi.1 h i)

end FewVectors
end AlekhnovichSize
