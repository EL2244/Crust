import Shared.LinearAlgebra.Logb
import Shared.LinearAlgebra.Subspaces
import TestableCodes.Test.Buckets

/-!
# The names of the positions do not matter

The positions of our codes are the strings of `n` bits, and those in Theorem 1.1 are the numbers below `N`. This file
carries a code and its test along a bijection.
-/

noncomputable section

namespace TestableCodes
open Filter Finset

variable {ι κ : Type} (σ : ι ≃ κ) {𝒞 : LinearCode F₂ ι} {d : ℕ}

/-- The same code, with other names for the positions. -/
def renameCode (𝒞 : LinearCode F₂ ι) : LinearCode F₂ κ :=
  Submodule.map (LinearEquiv.funCongrLeft F₂ F₂ σ).symm.toLinearMap 𝒞

/-- The same spot check, with other names for the positions. -/
def SpotCheck.rename (t : SpotCheck ι) : SpotCheck κ where
  queries := t.queries.map σ.toEmbedding
  verdict bits := t.verdict fun z => bits ⟨σ z, mem_map_of_mem σ.toEmbedding z.2⟩

theorem mem_renameCode {x : κ → F₂} : x ∈ renameCode σ 𝒞 ↔ x ∘ σ ∈ 𝒞 := Submodule.mem_map_equiv _

variable [Fintype ι] [Fintype κ]

theorem redundancy_renameCode : redundancy (renameCode σ 𝒞) = redundancy 𝒞 := by
  have dimension : (renameCode σ 𝒞).dim = 𝒞.dim := LinearEquiv.finrank_map_eq _ 𝒞
  simp only [redundancy, LinearCode.dim_dual, dimension, Fintype.card_congr σ]

theorem lt_minDist_renameCode (distance : d < 𝒞.minDist) : d < (renameCode σ 𝒞).minDist := by
  rw [lt_minDist_iff] at distance ⊢
  intro x codeword
  simpa only [← hammingNorm_eq_zero, hammingNorm_comp_equiv] using distance _ ((mem_renameCode σ).1 codeword)

theorem distanceTo_renameCode_le (x : κ → F₂) : distanceTo (renameCode σ 𝒞) x ≤ distanceTo 𝒞 (x ∘ σ) := by
  obtain ⟨c, codeword, nearest⟩ := (distanceTo_le_iff (𝒞 := 𝒞) (w := x ∘ σ)).1 le_rfl
  obtain ⟨c, rfl⟩ := σ.injective.surjective_comp_right c
  exact distanceTo_le_iff.2 ⟨c, (mem_renameCode σ).2 codeword, (hammingDist_comp_equiv σ x c).ge.trans nearest⟩

theorem IsLocalTest.rename {T : Law (SpotCheck ι)} (test : IsLocalTest 𝒞 d T) :
    IsLocalTest (renameCode σ 𝒞) d (T.map (.rename σ)) where
  few_queries _ renamed := by
    obtain ⟨t, ht, rfl⟩ := Law.mem_support_map.1 renamed
    simpa only [SpotCheck.rename, card_map, Fintype.card_congr σ] using test.few_queries t ht
  accepts x codeword := test.accepts (x ∘ σ) ((mem_renameCode σ).1 codeword)
  rejects x far := test.rejects (x ∘ σ) (far.trans (Nat.cast_le.2 (distanceTo_renameCode_le σ x)))

/-- Theorem 1.1 follows from codes on the strings of `n` bits, for infinitely many `n`. -/
theorem hasTestableCodes_of_frequently {C : ℕ}
    (h : ∃ᶠ n in atTop, ∃ (𝒞 : LinearCode F₂ (Position n)) (T : Law (SpotCheck (Position n))),
      d < 𝒞.minDist ∧ redundancy 𝒞 ≤ C * n ∧ IsLocalTest 𝒞 d T) : HasTestableCodes d C := by
  refine frequently_atTop.2 fun N => ?_
  obtain ⟨n, large, 𝒞, T, distance, small, test⟩ := frequently_atTop.1 h N
  let σ : Position n ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨2 ^ n, large.trans Nat.lt_two_pow_self.le, _, _, lt_minDist_renameCode σ distance, ?_, test.rename σ⟩
  rw [redundancy_renameCode, Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_two_pow]
  exact_mod_cast small

end TestableCodes
