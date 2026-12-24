import PlainMinRank.Uniform.Ladder
import PlainMinRank.Uniform.LeftFactor
import PlainMinRank.Uniform.ExactRanks

/-!
# Design, then garble: from noisy relations to two-sided MinRank

The ladder gives noise `L R j + Y j X` of the right size, in which only `Y` is uniform. Two more designs, each followed by a
garbling, make `R` uniform and then `L` and `X`.
-/

noncomputable section
namespace PlainMinRank.Uniform

/-- Two-sided MinRank is hard in all shapes up to `q ^ X`, with a factor `q ^ Δ` more public families than `m / w`. -/
def TwoSidedIsHard (l : Filter Scale) (X Δ : ℕ) : Prop :=
  ∀ p m b w, p ≤ X ∧ m ≤ X ∧ b ≤ X ∧ Δ ≤ w ∧ w ≤ m ∧ Δ ≤ p ∧ b + Δ ≤ p + w → ∀ᶠ s in l,
    s.tests.Near s.ε (twoSidedMinRank (s.q ^ p) (s.q ^ m) (s.q ^ b) (s.q ^ (m - w + Δ)) (s.q ^ (p - 2)) (s.q ^ w)) (unif _)

variable {l : Filter Scale} [Regime l] {X Δ o g δ Θ : ℕ}

theorem Hidden.mono {kind : Kind} {p m b K K' a a' w : ℕ} (h : Hidden l kind p m b K a w) (le : K ≤ K' ∧ a ≤ a') :
    Hidden l kind p m b K' a' w := by
  filter_upwards [h, Regime.large (l := l) 1] with s h hq
  exact h.mono le_rfl (Nat.pow_le_pow_right hq le.1) (Nat.pow_le_pow_right hq le.2) le_rfl

/-- **Proposition 18.3(b).** The factors of the noise are made uniform one after another, with a garbling after each design. -/
theorem Standing.twoSidedIsHard (h : Standing l (2 * X) o g (δ + o + 2) Θ) (J : ℕ) (reach : X ≤ J * δ) (gain : 3 * J + 10 ≤ g)
    (step : 8 ≤ δ) (margin : Θ + (J * (o + 4) + o + g + 20) ≤ Δ) : TwoSidedIsHard l X Δ := by
  intro p m b w fits
  have uniform_Y : Hidden l .yUniform (p + 1) (m + 1) b (m - w + Δ - 2) (p - 9) (w - 4) :=
    (h.ladder J (by omega) (by omega)).mono (by omega)
  have uniform_R : Hidden l .ryUniform (p + 1) (m + 1) b (m - w + Δ - 1) (p - 5) (w - 2) :=
    h.garble (uniform_Y.flood h.short (by omega))
  have uniform_all : Hidden l .uniform p m b (m - w + Δ) (p - 2) w := h.garble (uniform_R.exact_ranks (by omega))
  filter_upwards [uniform_all] with s ⟨ν, ⟨Ω, μ, f, uniform, eq⟩, hides⟩
  rw [eq, (funext uniform : f = fun _ => _), Law.bind_const] at hides
  rwa [twoSidedMinRank_eq]

/-- The choice of the parameters in Definition 11.1. The overhead `Δ` can be any fraction `1 / Z` of the sizes, because that of a
garbling is a constant multiple of the step `δ`, whatever the number `J` of steps. All exponents may be multiplied by `u`. -/
theorem twoSidedIsHard_of_relations (R c Z : ℕ) (hR : 0 < R) : ∃ D, 5 ≤ D ∧ ∀ u, 0 < u → ∀ (l : Filter Scale) [Regime l],
    (∀ g, u ≤ g → R * g ≤ D * u → HasRelations l (2 * (Z * (D * u))) (R * g) g) →
    (∀ k, 0 < k → k ≤ D * u → HasHints l (c * (k + 1)) k) → TwoSidedIsHard l (Z * (D * u)) (D * u) := by
  -- A garbling has overhead `A δ`. The step `δ = δ₀ u` is taken larger than all that accumulates in `J` rounds.
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * (2 * c + 3) + R * (2 * c + 4) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = Z * (A + 1) := ⟨_, rfl⟩
  obtain ⟨δ₀, hδ₀⟩ : ∃ δ₀, δ₀ = J * (R * (3 * J + 10) + 4) + R * (3 * J + 10) + (3 * J + 10) + 20 := ⟨_, rfl⟩
  refine ⟨(A + 1) * δ₀, by rw [Nat.succ_mul]; omega, fun u hu l _ relations hints => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (3 * J + 10) * u := ⟨_, rfl⟩
  have small : J * (R * g + 4) + R * g + g + 20 ≤ δ₀ * u := by
    rw [hg, hδ₀]
    linarith [Nat.le_mul_of_pos_right J hu]
  have gain : 3 * J + 10 ≤ g ∧ u ≤ g := hg ▸ ⟨Nat.le_mul_of_pos_right _ hu, Nat.le_mul_of_pos_left _ (by omega)⟩
  rw [mul_assoc (A + 1)] at relations hints ⊢
  generalize δ₀ * u = δ at *
  have total : (A + 1) * δ = 2 * (c * (2 * δ) + 3 * δ) + R * (c * (2 * δ) + 4 * δ) + δ := by rw [hA]; ring
  have gates := Nat.mul_le_mul_left c (show δ + R * g + 2 + 1 ≤ 2 * δ by omega)
  refine Standing.twoSidedIsHard (δ := δ) (Θ := 2 * (c * (2 * δ) + 3 * δ) + R * (c * (2 * δ) + 4 * δ))
    ⟨relations g gain.2 (by omega), ?_⟩ J (by rw [hJ, mul_assoc]) gain.1 (by omega) (by omega)
  exact ⟨_, c * (2 * δ) + 3 * δ, _, _, hints _ (by omega) (by omega), relations (c * (2 * δ) + 4 * δ) (by omega) (by omega),
    by omega, by omega, Nat.le_mul_of_pos_left _ hR, le_rfl⟩

end PlainMinRank.Uniform
