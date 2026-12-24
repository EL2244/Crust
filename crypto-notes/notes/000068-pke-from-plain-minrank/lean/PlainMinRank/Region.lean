import PlainMinRank.Region.Decrease

/-!
# Common-support pads from one point above the line (Sections 15 and 16)

Above the line, a blow-up consumes more members than it produces, so the recursion of Section 9 runs the wrong way. A second kind
of step makes up for that, if the point is close enough to the line. It is built as follows.

* `Region/Thin`: a few blow-ups still give pads on single matrices with few public matrices, and noise a little below full rank.
* `Region/Nest`, `Region/Chains`: substituting a pad for the left factor of the noise trades rank for public matrices, at the rate
  of the line.
* `Region/Round`, `Region/FiveStages`: five flattenings beat that rate by a small margin.
* `Region/RightFactor`, `Region/Substitution`, `Region/TallInstance`: garbling makes the right factor of this pad uniform, and a
  whole MinRank instance is substituted for it. The result is a family with many members and one secret.
* `Region/Decrease`: so a wide family is expressed by seven narrower ones.

This file iterates the last step, until the entries of the families are few enough to be the secret.
-/

noncomputable section
namespace PlainMinRank

/-- With `τ = δ / D` and `η = E τ`, the three scales of a step are far enough apart. -/
structure Ratios (ε : ℝ) (D E : ℕ) : Prop where
  large : 100 ≤ E ∧ 1000 ≤ D
  square : 400000 * D ≤ E ^ 2
  apart : 8 * E * excessDivisor 5 ≤ D
  near : 4 * (ε * D) ≤ 1

variable {l : Filter Scale} [Regime l] {y ε ζ : ℝ} {D E Z g : ℕ}

/-- Each of the five stages squares the ratio of two scales. That is where the bound on `ε` in Theorem 14.1 comes from. -/
theorem exists_ratios (nonneg : 0 ≤ ε) (near : ε ≤ 1 / 2 ^ 1330) : ∃ D E, Ratios ε D E := by
  obtain ⟨D, E, large, square, apart, fits⟩ :
      ∃ D E : ℕ, (100 ≤ E ∧ 1000 ≤ D) ∧ 400000 * D ≤ E ^ 2 ∧ 8 * E * excessDivisor 5 ≤ D ∧ 4 * D ≤ 2 ^ 1330 :=
    ⟨2 ^ 1300, 2 ^ 660, by decide +kernel⟩
  generalize 1330 = bits at near fits
  replace fits : (4 * D : ℝ) ≤ 2 ^ bits := by exact_mod_cast fits
  exact ⟨D, E, large, square, apart,
    by linarith only [(le_div_iff₀ (by positivity)).1 near, mul_le_mul_of_nonneg_left fits nonneg]⟩

theorem Ratios.margins {δ τ : ℕ} (ratios : Ratios ε D E) (nonneg : 0 ≤ ε) (large : 1000 * ζ ≤ τ) (lower : D * τ ≤ δ)
    (upper : δ ≤ D * (2 * τ)) : Margins ε ζ δ (E * τ) τ where
  τ_large := large
  near := by
    linarith [mul_le_mul_of_nonneg_right ratios.near τ.cast_nonneg,
      mul_le_mul_of_nonneg_left (show (δ : ℝ) ≤ D * (2 * τ) by exact_mod_cast upper) nonneg]
  τ_small := Nat.mul_le_mul_right τ ratios.large.1
  square := by linarith only [Nat.mul_le_mul_right τ upper, Nat.mul_le_mul_right (τ ^ 2) ratios.square]
  η_small := by linarith only [Nat.mul_le_mul_right τ ratios.apart, lower]

namespace HighPoint
variable (point : HighPoint l y ε ζ) (hints : ∀ k, HasHints l (k + 3) k) (ratios : Ratios ε D E) (hZ : ζ ≤ Z)
include point hints ratios hZ

/-- The recursion on wide families. Each step multiplies `δ` by `1 - 1 / D`, until it is `D g`. The matrices have to be large
enough to last until then. Further steps only make them smaller. -/
theorem recursion (large : 1000 * Z ≤ g) (δ L : ℕ) (hδ : D * g ≤ δ) (hL : δ = D * g ∨ 6 * Z * D * δ ≤ L) :
    ReachesWide l ((6 * Z + 3) * (D * g)) g L δ := by
  induction L using Nat.strong_induction_on generalizing δ with | _ L ih => ?_
  have D_pos : 0 < D := lt_of_lt_of_le (by decide) ratios.large.2
  by_cases room : 3 * (Z * δ) ≤ L
  · obtain ⟨τ, le_τ, lower, upper⟩ : ∃ τ, g ≤ τ ∧ D * τ ≤ δ ∧ δ < D * (τ + 1) :=
      ⟨δ / D, (Nat.le_div_iff_mul_le D_pos).2 (by linarith only [hδ]), Nat.mul_div_le δ D, Nat.lt_mul_div_succ δ D_pos⟩
    have Z_pos : 5 ≤ Z := by exact_mod_cast point.five_le.trans hZ
    replace upper : δ ≤ D * (2 * τ) := upper.le.trans (Nat.mul_le_mul_left D (by omega))
    have margins := ratios.margins (ζ := ζ) point.nonneg
      (by linarith [show (1000 * Z : ℝ) ≤ τ by exact_mod_cast large.trans le_τ]) lower upper
    refine point.decrease hints margins (Z := Z * δ) (δ' := max (D * g) (δ - τ)) (by push_cast; gcongr) (by omega)
      fun L' lt close => ih L' lt _ (le_max_left _ _) ?_
    by_cases done : δ - τ ≤ D * g
    · exact .inl (max_eq_left done)
    obtain ⟨δ', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : τ ≤ δ)
    rw [max_eq_right (by omega), Nat.add_sub_cancel]
    exact .inr (by linarith only [hL.resolve_left (by omega), close, Nat.mul_le_mul_left Z upper])
  · obtain rfl := hL.resolve_right fun h => room (by linarith only [h, Nat.mul_le_mul_left (Z * δ) D_pos, Nat.zero_le (Z * δ)])
    exact .of_entries (by linarith only [room])

/-- **Proposition 16.10.** A family of square matrices is stacked from a wide one. -/
theorem pads : HasPadsOfAllShapes l (2 * (6 * Z + 3) * D + 1) (6 * Z * D + 1) (1000 * Z + 1) := fun p d g hg hd hp => by
  have secret : (6 * Z + 3) * (D * (g + 1)) + 1 ≤ (2 * (6 * Z + 3) * D + 1) * g := by
    linarith only [Nat.mul_le_mul_left ((6 * Z + 3) * D + 1) (by omega : 1 ≤ g)]
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (Nat.le_mul_of_pos_left d (by omega)) hp)
  have wide := point.recursion hints ratios hZ (g := g + 1) (by omega) d L
    (le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 6 * Z + 3)) (by omega)) (.inr (by linarith only [hp]))
  filter_upwards [(Reaches.fill (p := L + d) (d := d) (m := L + d) wide).familyPad, Regime.large (l := l) 1] with s pad hq
  exact Tests.Pad.mono pad le_rfl (Nat.pow_le_pow_right hq secret) subset_rfl

end HighPoint

/-- **Pads of all shapes from the point of Theorem 14.1.** The constants depend only on the point. -/
theorem pads_of_high_point (high : 4 / 5 ≤ y) (lt_one : y < 1) (nonneg : 0 ≤ ε) (near : ε ≤ 1 / 2 ^ 1330) :
    ∃ ρ lam g₀, 0 < ρ ∧ 0 < lam ∧ ∀ (l : Filter Scale) [Regime l], HardAt l ((2 + ε) * (1 - y)) y →
      (∀ k, HasHints l (k + 3) k) → HasPadsOfAllShapes l ρ lam g₀ := by
  obtain ⟨D, E, ratios⟩ := exists_ratios nonneg near
  obtain ⟨Z, hZ⟩ := exists_nat_ge (1 - y)⁻¹
  have small : ε ≤ 1 / 1000 := by
    linarith only [ratios.near, nonneg, mul_le_mul_of_nonneg_left (show (1000 : ℝ) ≤ D by exact_mod_cast ratios.large.2) nonneg]
  exact ⟨_, _, _, Nat.succ_pos _, Nat.succ_pos _, fun l _ hard hints =>
    HighPoint.pads ⟨hard, high, lt_one, inv_mul_cancel₀ (sub_pos.2 lt_one).ne', nonneg, small⟩ hints ratios hZ⟩

end PlainMinRank
