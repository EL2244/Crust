import AffineExtractors.Election.Sizes
import AffineExtractors.Ladder

/-!
# Extraction with a good seed

Section 9.1. A candidate is good for a subspace if its linear map keeps `e` dimensions of it, and one good candidate
makes a seed good. Almost all candidates are good, and the output for a good seed ignores everything of lower degree.
-/

noncomputable section

namespace AffineExtractors.Election

open Finset Module

variable {n b R : ℕ}

def Good (E : Election) (U : Submodule 𝔽₂ (BitString n)) (z : E.Candidate) : Prop :=
  E.e ≤ finrank 𝔽₂ (U.map (folded E.e z))

def GoodSeed (E : Election) (U : Submodule 𝔽₂ (BitString n)) (ζ : E.Seed) : Prop := ∃ i, E.Good U (ζ i)

variable {E : Election} {U : Submodule 𝔽₂ (BitString n)} {ζ : E.Seed}

theorem goodSeed_list {C : Finset E.Candidate} (light : #C ≤ E.L) : (∃ z ∈ C, E.Good U z) → E.GoodSeed U (E.list C)
  | ⟨z, mem, good⟩ => by
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem (Complexity.mem_sorted.2 mem)
    have := Complexity.length_sorted C
    exact ⟨⟨i, by omega⟩, by rwa [list, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]⟩

theorem shorten_apply (x : BitString n) (i : Fin (8 * E.L)) (j : Fin (E.e * E.χ)) :
    E.shorten ζ x (finProdFinEquiv (i, j)) = folded E.e (ζ i) x j := by
  simp only [shorten, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, Equiv.symm_apply_apply]

/-- The map of a seed has at least the rank of each of its parts. -/
theorem GoodSeed.le_finrank : E.GoodSeed U ζ → E.e ≤ finrank 𝔽₂ (U.map (E.shorten ζ))
  | ⟨i, good⟩ => by
    have part : folded E.e (ζ i) = LinearMap.funLeft 𝔽₂ 𝔽₂ (fun j => finProdFinEquiv (i, j)) ∘ₗ E.shorten (n := n) ζ :=
      LinearMap.ext fun x => funext fun j => by rw [LinearMap.comp_apply, LinearMap.funLeft_apply, shorten_apply]
    rw [Good, part, Submodule.map_comp] at good
    exact good.trans (Submodule.finrank_map_le _ _)

namespace Fits

variable (fits : E.Fits n)
include fits

/-! ## Most seeds are good -/

theorem goodSeed_const {z : E.Candidate} (good : E.Good U z) : E.GoodSeed U fun _ => z :=
  ⟨⟨0, by linarith [fits.le_L]⟩, good⟩

/-- At most `n²` of the `n⁶` candidates are bad. -/
theorem pr_bad_le (large : E.e ≤ finrank 𝔽₂ U) : ((unif E.Candidate).pr fun z => ¬E.Good U z) ≤ n ^ 2 / 2 ^ E.χ := by
  simp only [Good, not_le]
  rw [pr_unif, card_bitString, Nat.cast_pow, Nat.cast_ofNat, sq]
  gcongr
  exact_mod_cast (card_lossy_le fits.n_lt large).trans (Nat.mul_le_mul_right n fits.e_le_n)

theorem pr_bad_seed_le (large : E.e ≤ finrank 𝔽₂ U) :
    ((unif (BitString E.m)).pr fun v => ¬E.GoodSeed U (E.split v)) ≤ E.η ^ 5 := by
  have uniform : law E.split = unif E.Seed :=
    law_bijective ((finProdFinEquiv.symm.arrowCongr (.refl 𝔽₂)).trans (Equiv.curry _ _ _)).bijective
  have eight : (n ^ 2 / 2 ^ E.χ : ℝ) ^ 8 ≤ (2⁻¹ ^ E.χ) ^ 5 := by
    have : (n ^ 2) ^ 8 ≤ (2 ^ E.χ) ^ 3 := le_trans
      (by simp only [← pow_mul]; exact Nat.pow_le_pow_right fits.one_lt_n.le (by norm_num))
      (Nat.pow_le_pow_left fits.many_candidates 3)
    calc _ ≤ ((2 ^ E.χ) ^ 3 / (2 ^ E.χ) ^ 8 : ℝ) := by rw [div_pow]; gcongr ?_ / _; exact_mod_cast this
      _ = _ := by rw [inv_pow]; field_simp
  calc _ = ((unif E.Candidate).pr fun z => ¬E.Good U z) ^ (8 * E.L) := by
        rw [pr_unif_comp uniform fun ζ => ¬E.GoodSeed U ζ]
        simp only [GoodSeed, not_exists]
        rw [pr_unif_forall fun z => ¬E.Good U z, Fintype.card_fin]
    _ ≤ ((2⁻¹ ^ E.χ) ^ 5) ^ E.L := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity)
          ((pow_le_pow_left₀ (Law.pr_nonneg _ _) (fits.pr_bad_le large) 8).trans eight) _
    _ = E.η ^ 5 := by rw [η]; ring

/-! ## The output for a fixed seed -/

theorem R₀_pos : 0 < E.R₀ := by have := fits.m_pos; unfold R₀ T; positivity

theorem B_degree (low : E.R₀ ≤ R) (ζ : E.Seed) : MapDegreeLE (E.B (n := n) b R ζ) (2 * R + 3) :=
  (rung_degree (fits.R₀_pos.trans_le low)).comp_linear _

/-- **Lemma 9.4.** The output for a good seed ignores lower degree. That it then ignores equations of lower degree too
is `Ignores.on_variety`. -/
theorem B_ignores (short : b ≤ E.m) (low : E.R₀ ≤ R) (high : R ≤ E.m ^ 5) (good : E.GoodSeed U ζ) (x₀ : BitString n) :
    Ignores (affineSource x₀ U) (2 * R + 2) (2⁻¹ ^ E.m ^ 3) (E.B b R ζ) := by
  have seven : 7 ≤ E.T := by have := fits.le_m; unfold T; omega
  refine rung_ignores (by omega) (le_trans ?admissible low) ?short ?room _ ?dense x₀
  case admissible => unfold R₀; linarith [Nat.mul_le_mul_left E.T seven]
  case short => exact E.length_eq ▸ short.trans (Nat.le_self_pow (by norm_num) _)
  case room => exact E.length_eq ▸ fits.room (fits.R₀_pos.trans_le low) high
  case dense => exact le_of_eq_of_le (by rw [length_eq, T, e]; ring) (Nat.mul_le_mul_left _ good.le_finrank)

end Fits

end AffineExtractors.Election
