import NashFromLpn.Definitions

/-!
# Imitation games

Pay the column player for choosing the same strategy as the row player. In an equilibrium the column player then uses only
strategies that the row player uses often, and these are nearly best replies to the column player's own mixture. So we can
forget the row player, and deal with a single list of probabilities.
-/

noncomputable section
namespace NashFromLpn.Imitation
open Matrix

variable {S : Type} {m : ℕ} {R : S → S → ℚ} {ε δ : ℚ}

/-- The game in which the row player has the payoffs `R` and the column player imitates. The strategies are numbered by `φ`. -/
def game [Nonempty S] (R : S → S → ℚ) (between : ∀ r s, R r s ∈ Set.Icc 0 1) (φ : S ≃ Fin m) : Game where
  m := m
  n := m
  A i j := R (φ.symm i) (φ.symm j)
  B i j := if i = j then 1 else 0
  nonempty := and_self_iff.2 (φ Classical.ofNonempty).pos
  payoffs i j := ⟨between _ _, by by_cases h : i = j <;> simp [h]⟩

/-- Every strategy to which `y` gives a probability above `δ` is, up to `δ`, a best reply to `y`. -/
structure BestReplyToItself [Fintype S] (R : S → S → ℚ) (δ : ℚ) (y : S → ℚ) : Prop where
  mixed : y ∈ stdSimplex ℚ S
  best : ∀ r r', δ < y r → ∑ s, R r' s * y s ≤ ∑ s, R r s * y s + δ

/-- One way to deviate is to play `j` in place of `i`. -/
theorem gain_le {x u : Fin m → ℚ} (mixed : x ∈ stdSimplex ℚ _) (best : ∀ x' ∈ stdSimplex ℚ _, x' ⬝ᵥ u ≤ x ⬝ᵥ u + ε)
    (i j : Fin m) : x i * (u j - u i) ≤ ε := by
  have moved : x + Pi.single j (x i) - Pi.single i (x i) ∈ stdSimplex ℚ _ := by
    refine ⟨fun k => ?_, by simp [Finset.sum_add_distrib, mixed.2]⟩
    have := mixed.1
    simp only [Pi.sub_apply, Pi.add_apply, Pi.single_apply]
    grind
  have := best _ moved
  simp only [sub_dotProduct, add_dotProduct, single_dotProduct] at this
  linarith

/-- **The imitator's strategy is a best reply to itself.** -/
theorem bestReplyToItself [Fintype S] [Nonempty S] {between : ∀ r s, R r s ∈ Set.Icc 0 1} {φ : S ≃ Fin m} {x y : Fin m → ℚ}
    (h : (game R between φ).IsEquilibrium ε ⟨x, y⟩) (fine : 2 * m * ε ≤ δ) : BestReplyToItself R δ fun s => y (φ s) := by
  have hx : x ∈ stdSimplex ℚ (Fin m) := h.mixed.1
  have hy : y ∈ stdSimplex ℚ (Fin m) := h.mixed.2
  have row (r r' : S) : x (φ r) * (∑ s, R r' s * y (φ s) - ∑ s, R r s * y (φ s)) ≤ ε := by
    simpa only [← φ.sum_comp, φ.symm_apply_apply] using
      gain_le (u := fun i => ∑ j, R (φ.symm i) (φ.symm j) * y j) hx h.row (φ r) (φ r')
  have column : ∀ i j, y i * (x j - x i) ≤ ε := gain_le hy fun y' mixed => by
    have : x ⬝ᵥ 1 *ᵥ y' ≤ x ⬝ᵥ 1 *ᵥ y + ε := h.column y' mixed
    simpa only [one_mulVec, dotProduct_comm x] using this
  -- If a product is at most `ε` and one factor is at least `1 / (2 m)`, then the other is at most `δ`.
  have other {a b : ℚ} (product : a * b ≤ ε) (large : 1 ≤ 2 * m * a) : b ≤ δ := by
    have nonneg : 0 ≤ ε := by simpa using row Classical.ofNonempty Classical.ofNonempty
    have := m.cast_nonneg (α := ℚ)
    obtain small | pos := le_total b 0
    · exact small.trans (le_trans (by positivity) fine)
    · linarith [mul_le_mul_of_nonneg_right large pos, mul_le_mul_of_nonneg_left product this]
  refine ⟨⟨fun s => hy.1 _, (φ.sum_comp y).trans hy.2⟩, fun r r' often => ?_⟩
  obtain ⟨j, -, favorite⟩ : ∃ j ∈ Finset.univ, 1 ≤ m * x j :=
    Finset.exists_le_of_sum_le ⟨φ r, Finset.mem_univ _⟩ (by simp [← Finset.mul_sum, hx.2])
  have imitated : 1 ≤ 2 * m * x (φ r) :=
    le_of_not_gt fun rare => often.not_ge (other ((mul_comm ..).trans_le (column (φ r) j)) (by linarith))
  linarith [other (row r r') imitated]

end NashFromLpn.Imitation
