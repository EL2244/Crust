import LinearLength.Background.Codes
import Shared.Algebra.Codes.ReedSolomon

/-! # Placing a local code around an unknown -/

noncomputable section

namespace LinearLength
open Finset LinearCode

variable {ι E F : Type} [Fintype ι] [Fintype E] [Field F]

theorem dim_restricted_map (T : LinearCode F E) (around : ι ↪ E) (S : Finset ι) :
    (restricted T (S.map around)).dim = (restricted (T.restrict around) S).dim := by
  have twice : (T.restrict around).restrict (Subtype.val : S → ι) = T.restrict fun i : S => around i :=
    (Submodule.map_comp ..).symm
  have deleted := T.dim_restrict_add_dim_vanishingOn fun i : S => around i
  rw [show (Set.range fun i : S => around i) = S.map around by ext; simp] at deleted
  have zeroed := dim_restricted_add_dim_vanishingOn T (S.map around)
  rw [dim_restricted _ S, twice]
  omega

/-- A local code on the positions `around i` can be regarded as a code on all the positions. -/
theorem HasUniformRate.exists_localCode {L : LinearCode F ι} {ρ : ℝ} (uniform : HasUniformRate L univ ρ)
    {T : LinearCode F E} (around : ι ↪ E) (contained : ∀ β ∈ T, β ∘ around ∈ L) :
    ∃ L', restricted T (univ.map around) ≤ L' ∧ HasUniformRate L' (univ.map around) ρ := by
  let lifted : LinearCode F E := L.comap (LinearMap.funLeft F F around)
  have back : lifted.restrict around = L :=
    Submodule.map_comap_eq_of_surjective (LinearMap.funLeft_surjective_of_injective F F _ around.injective) L
  refine ⟨restricted lifted (univ.map around), restricted_mono contained, ?_, fun S subset => ?_⟩
  · rw [dim_restricted_map, back, restricted_univ, card_map, uniform.1]
  · rw [restricted_restricted subset]
    obtain ⟨S, -, rfl⟩ := subset_map_iff.1 subset
    rw [dim_restricted_map, back, card_map]
    exact uniform.2 S (subset_univ S)

/-- A Reed–Solomon code has uniform rate, because it takes all values on any `d` positions. -/
theorem hasUniformRate_reedSolomon [Nonempty ι] {α : ι → F} (distinct : α.Injective) {d : ℕ} (hd : d ≤ Fintype.card ι) :
    HasUniformRate (reedSolomon α d) univ (d / Fintype.card ι) := by
  have pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨by rw [dim_reedSolomon distinct hd, card_univ, div_mul_cancel₀ _ pos.ne'], fun S _ => ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ pos]
  norm_cast
  obtain few | many := le_total #S d
  · rw [dim_restricted_of_takesAllValues (exists_mem_reedSolomon_agree distinct few), mul_comm]
    exact Nat.mul_le_mul_left _ hd
  · have none : (reedSolomon α d).vanishingOn S = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun β hβ => eq_zero_of_mem_reedSolomon distinct hβ.1 many hβ.2
    have full := dim_restricted_add_dim_vanishingOn (reedSolomon α d) S
    rw [none, dim.eq_1 ⊥, finrank_bot, dim_reedSolomon distinct hd] at full
    exact Nat.mul_le_mul full.ge (card_le_univ S)

end LinearLength
