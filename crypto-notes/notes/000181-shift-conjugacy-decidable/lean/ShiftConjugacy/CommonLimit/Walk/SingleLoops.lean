import ShiftConjugacy.CommonLimit.Walk.ShortOrbits
/-!
# An orbit on a vertex of its own

To rotate an orbit we need it as a single loop, beside an isolated vertex, and to exchange two orbits we need two such
loops. One or two more cuts provide them. In the paper they come from Proposition 8.6(a).
-/
namespace ShiftConjugacy.Walks
open PowerSeries Matrix Finset
variable [Radius] {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℝ} {x x₀ : ι → Series} {W : SeriesMatrix ι} {k n d s : ℕ}
  {y : ℕ → Series}

/-- Safe steps lead to a diagonal graph in which one vertex has the single loop t^d and another is isolated. -/
def HasOrbit (c : ℝ) (W : SeriesMatrix ι) (d : ℕ) : Prop :=
  ∃ x i j, SafeWalk c W (diagonalGraph x) ∧ (∀ k, Loop (x k)) ∧ i ≠ j ∧ x i = X ^ d ∧ x j = 0

/-- The same with two such loops. -/
def HasTwoOrbits (c : ℝ) (W : SeriesMatrix ι) (d : ℕ) : Prop :=
  ∃ x i j l, SafeWalk c W (diagonalGraph x) ∧ (∀ k, Loop (x k)) ∧ i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
    x i = X ^ d ∧ x j = X ^ d ∧ x l = 0

/-- Any loop that is left can be cut off. -/
theorem CutStage.hasOrbit (hc : 0 < c) (h : CutStage c W x₀ k n y x) (space : n + 2 < s) (hd : 1 ≤ d) {i : ι}
    (loop : 0 < coeff d (x i)) : HasOrbit c (pad (.inl : ι ↪ ι ⊕ Fin s) W) d := by
  have he := pos_X_pow hd
  have hle := X_pow_le (h.loop i).pos.nonneg loop
  have last := walk_cutting (ι := ι ⊕ Fin s) (i := .inl i) (j := .inr ⟨n, by omega⟩) hc (h.loops s) (by simp)
    (h.isolated n le_rfl) he hle
  refine ⟨_, .inr ⟨n, by omega⟩, .inr ⟨n + 1, by omega⟩, (h.walk s (by omega)).trans last,
    all_update (all_update (h.loops s) _ ((h.loop i).of_le he hle)) _ ((h.loop i).remainder he hle), ?_⟩
  simp only [Function.update_apply]
  simp [h.isolated (n + 1) n.le_succ]

/-- If more than k points of period k are left, two loops t^k can be cut off. -/
theorem CutStage.hasTwoOrbits (hc : 0 < c) (h : CutStage c W x₀ k n y x) (space : n + 2 < s) (hk : 1 ≤ k)
    (points : (k : ℤ) < coeff k (∑ i, loopPoints (x i))) : HasTwoOrbits c (pad (.inl : ι ↪ ι ⊕ Fin s) W) k := by
  obtain ⟨x₁, once, count, -⟩ := h.cut hc hk (by omega)
  obtain ⟨x₂, twice, -⟩ := once.cut hc hk
    (by rw [count, map_sub, coeff_loopPoints_X_pow hk (by omega), ite_eq_left dvd_rfl]; omega)
  refine ⟨_, .inr ⟨n, by omega⟩, .inr ⟨n + 1, by omega⟩, .inr ⟨n + 2, space⟩, twice.walk s space.le, twice.loops s, ?_⟩
  simp [Function.update_apply, h.isolated (n + 2) (by omega)]

end ShiftConjugacy.Walks
