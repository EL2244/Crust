import Mathlib
/-!
# Best exponents

The proofs do not follow the loop through its rounds. They take the infimum of one exponent and the
supremum of the other. These need not be attained, but a strict inequality that holds for them also
holds for exponents that are attained.
-/
namespace SatTimeSpace
open Filter Topology

/-- `β` is the infimum of `B`, and `γ` is the supremum of `Γ`. -/
structure Best (B Γ : Set ℝ) (β γ : ℝ) : Prop where
  inf : IsGLB B β
  sup : IsLUB Γ γ

variable {B Γ : Set ℝ} {β γ : ℝ}

theorem exists_best {low high : ℝ} (hB : 1 ∈ B) (hΓ : 1 ∈ Γ) (below : ∀ b ∈ B, low ≤ b)
    (above : ∀ g ∈ Γ, g ≤ high) : ∃ β γ, Best B Γ β γ ∧ low ≤ β ∧ 1 ≤ γ :=
  have inf := isGLB_csInf ⟨1, hB⟩ ⟨low, below⟩
  have sup := isLUB_csSup ⟨1, hΓ⟩ ⟨high, above⟩
  ⟨_, _, ⟨inf, sup⟩, inf.2 below, sup.1 hΓ⟩

/-- What holds near the best exponents holds for some that are attained. -/
theorem Best.attained (best : Best B Γ β γ) {P : ℝ × ℝ → Prop} (near : ∀ᶠ p in 𝓝 (β, γ), P p) :
    ∃ b ∈ B, ∃ g ∈ Γ, P (b, g) := by
  have limit : (β, γ) ∈ closure (B ×ˢ Γ) :=
    closure_prod_eq.ge ⟨best.inf.mem_closure best.inf.nonempty, best.sup.mem_closure best.sup.nonempty⟩
  obtain ⟨⟨b, g⟩, holds, hb, hg⟩ := mem_closure_iff_nhds.1 limit _ near
  exact ⟨b, hb, g, hg, holds⟩

/-- What holds near `x` holds for some rational number above `x`. -/
theorem exists_rat_above {x : ℝ} {P : ℝ → Prop} (near : ∀ᶠ y in 𝓝 x, P y) :
    ∃ q : ℚ, x < q ∧ P q := by
  obtain ⟨u, hu, holds⟩ := exists_Ico_subset_of_mem_nhds near (exists_gt x)
  obtain ⟨q, above, below⟩ := exists_rat_btwn hu
  exact ⟨q, above, holds ⟨above.le, below⟩⟩

end SatTimeSpace
