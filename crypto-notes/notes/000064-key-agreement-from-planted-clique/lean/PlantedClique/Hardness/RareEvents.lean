import PlantedClique.Hardness.Links

/-!
# Rare events stay rare (Lemma 10.4)

A test that accepts planted instances much more often than noise would reveal a hidden set, in a hypergraph of one order
more (`exists_reveals`). By Theorem 10.2 no small tests do that (`not_reveals`).
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Complexity Filter Finset

/-! ## No small tests reveal a hidden set -/

/-- Among `p n` vertices, a hidden set of the largest size that Theorem 10.2 allows nearly always has more than
`√n / lg² n` vertices in each of `p` parts. -/
private theorem exists_set_size (A : Type) [Fintype A] {p : ℕ} (parts : Fintype.card A = p) (pos : (0 : ℝ) < p) :
    ∀ᶠ n : ℕ in atTop, ∃ s ≤ p * n, ((p * n : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ s ∧ s ≤ √(p * n : ℕ) / Real.log (p * n : ℕ) ∧
      ∀ vertex : A × Fin n ↪ Fin (p * n),
        (uniformSubset (p * n) s).pr (¬Spread vertex (√n / Real.logb 2 n ^ 2 + 1) ·) ≤ 0.01 := by
  let s (n : ℕ) : ℕ := ⌊√(p * n : ℕ) / Real.log (p * n : ℕ)⌋₊
  let k (n : ℕ) : ℝ := √n / Real.logb 2 n ^ 2 + 1
  have estimates : ∀ᶠ n : ℕ in atTop, s n ≤ p * n ∧ ((p * n : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ s n ∧ 2 * p * k n ≤ s n ∧
      p * Real.exp (-(k n / p)) ≤ 0.01 := by
    simp only [s, k]
    growth
  filter_upwards [estimates] with n ⟨fits, large, share, rare⟩
  refine ⟨s n, fits, large, Nat.floor_le (by positivity), fun vertex => ?_⟩
  exact (pr_not_spread_le vertex (Nat.cast_pos.1 pos) fits share).trans (by rwa [parts])

/-- By Theorem 10.2, tests of polynomial size cannot reveal, at an inverse polynomial threshold, all hidden sets that
are well spread over the parts. -/
private theorem not_reveals (assumption : PlantedCliqueAssumption) (A : Type) [Fintype A] [Nonempty A] {P d : ℕ}
    (hP : 2 ≤ P) {δ : ℝ} (hδ : 0 < δ) (hd : 2 ≤ d) : ∀ᶠ n : ℕ in atTop, ∃ (N : ℕ) (vertex : A × Fin n ↪ Fin N),
      ∀ (θ t : ℝ) (g : Fin N → (Subsets N P → Bool) → ℝ), |θ| ≤ 4 * (n : ℝ) ^ (-δ) → 1 / (n ^ d : ℕ) ≤ t →
      (∀ y, Tossable (n ^ d) (g y)) → ¬∀ S, Spread vertex (√n / Real.logb 2 n ^ 2 + 1) S →
        Reveals g t (1 / n ^ 2) (withDenseSubhypergraph P N θ S) S := by
  obtain ⟨K, find⟩ := findable_of_reveals
  obtain ⟨p, parts⟩ : ∃ p, Fintype.card A = p := ⟨_, rfl⟩
  have pos : (0 : ℝ) < p := Nat.cast_pos.2 (parts ▸ Fintype.card_pos)
  -- We use the theorem on `p n` vertices, with `δ / 2` in place of `δ`.
  have hard := (show Tendsto (p * ·) atTop atTop by growth).eventually <|
    subhypergraphs_are_hard assumption P hP (δ / 2) (half_pos hδ) (d * K + 1)
  have estimates : ∀ᶠ n : ℕ in atTop, 2 ≤ n ^ d ∧ 4 * (n : ℝ) ^ (-δ) ≤ ((p * n : ℕ) : ℝ) ^ (-(δ / 2)) ∧
    (p * n : ℕ) * (1 / (n ^ d : ℕ) + 1 / n ^ 2 : ℝ) ≤ 0.04 := by growth
  filter_upwards [hard, exists_set_size A parts pos, estimates]
    with n hard ⟨s, fits, low, high, spread⟩ ⟨two, faint, errors⟩
  obtain ⟨vertex⟩ : Nonempty (A × Fin n ↪ Fin (p * n)) := Function.Embedding.nonempty_of_card_le (by simp [parts])
  refine ⟨p * n, vertex, fun θ t g hθ noticeable tests reveals => ?_⟩
  have found : Findable (withDenseSubhypergraph P (p * n) θ) s (p * n * (n ^ d) ^ K) 0.95 :=
    find _ _ s _ _ g t _ _ two fits (by positivity) noticeable tests reveals (by linarith only [errors, spread vertex])
  have size : p * n * (n ^ d) ^ K ≤ (p * n) ^ (d * K + 1) := by
    rw [pow_succ', pow_mul]
    gcongr
    exact Nat.le_mul_of_pos_left n (Nat.cast_pos.1 pos)
  exact hard θ (hθ.trans faint) s low high (found.mono size)

/-! ## The lemma -/

/-- Suppose that the bound of the lemma fails, for `p` parts and a test with the means `x` and `x₀`. Then there is a
threshold as `exists_reveals` asks for, with `ζ = 1 / n²`, and it is at least an inverse polynomial. -/
private theorem exists_threshold (p C : ℕ) : ∃ d ≥ C + 2, ∀ᶠ n : ℕ in atTop, ∀ x x₀ : ℝ,
    (n : ℝ) ^ (p + 5) * √x₀ + 1 / (n : ℝ) ^ C < x →
      ∃ t : ℝ, 1 / (n ^ d : ℕ) ≤ t ∧ x₀ ≤ 1 / n ^ 2 * t ∧ 3 * t = 1 / n ^ 2 * (x / (n + 1) ^ p) ^ 2 := by
  -- The threshold is `w n * x²`.
  let w (n : ℕ) : ℝ := 1 / n ^ 2 * (1 / (n + 1) ^ p) ^ 2 / 3
  have estimates : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 1 / (n ^ (2 * C + 2 * p + 3) : ℕ) ≤ w n * (1 / (n : ℝ) ^ C) ^ 2 ∧
      1 ≤ 1 / n ^ 2 * w n * ((n : ℝ) ^ (p + 5)) ^ 2 := by
    simp only [w]
    growth
  refine ⟨2 * C + 2 * p + 3, by omega, ?_⟩
  filter_upwards [estimates] with n ⟨hn, polynomial, room⟩ x x₀ often
  have noticeable : 1 / (n : ℝ) ^ C ≤ x := (le_add_of_nonneg_left (by positivity)).trans often.le
  have seldom : (n : ℝ) ^ (p + 5) * √x₀ ≤ x := (le_add_of_nonneg_right (by positivity)).trans often.le
  refine ⟨w n * x ^ 2, polynomial.trans (by gcongr), ?_, by ring⟩
  calc x₀ ≤ √x₀ ^ 2 := (Real.sqrt_le_iff.1 le_rfl).2
    _ ≤ 1 / n ^ 2 * w n * ((n : ℝ) ^ (p + 5)) ^ 2 * √x₀ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) room
    _ = 1 / n ^ 2 * (w n * ((n : ℝ) ^ (p + 5) * √x₀) ^ 2) := by ring
    _ ≤ 1 / n ^ 2 * (w n * x ^ 2) := by gcongr

/-- **Lemma 10.4.** Suppose that a nonnegative test of polynomial size has a mean of at least `x` on every partitioned
instance whose hidden sets have given sizes. Unless `x` is tiny, its mean on uniform signs is at least about `x²`,
divided by a power of `n` that depends only on the number of parts. -/
theorem rare_events (assumption : PlantedCliqueAssumption) (A : Type) [Fintype A] [Nonempty A] {P : ℕ} (hP : 1 ≤ P)
    {δ : ℝ} (hδ : 0 < δ) (C : ℕ) : ∀ᶠ n : ℕ in atTop,
      ∀ (J : Type) [Fintype J] (edge : J → Finset (A × Fin n)), Function.Injective edge → (∀ j, #(edge j) = P) →
      ∀ size : A → ℕ, (∀ a, size a ≤ √n / Real.logb 2 n ^ 2) → ∀ θ : ℝ, |θ| ≤ (n : ℝ) ^ (-δ) →
      ∀ f : (J → Bool) → ℝ, Tossable (n ^ C) f → (∀ y, 0 ≤ f y) →
      ∀ x : ℝ, (∀ S : A → Finset (Fin n), (∀ a, #(S a) = size a) → x ≤ (partitioned edge θ S).ex f) →
        x ≤ (n : ℝ) ^ (Fintype.card A + 5) * √((unif _).ex f) + 1 / (n : ℝ) ^ C := by
  obtain ⟨d, larger, thresholds⟩ := exists_threshold (Fintype.card A) C
  have hard := not_reveals assumption A (P := P + 1) (d := d) (by omega) hδ (by omega)
  have estimates : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 4 * (n : ℝ) ^ (-δ) ≤ 1 ∧ 4 * n ^ C + 2 ≤ n ^ d := by growth
  filter_upwards [thresholds, hard, estimates] with n thresholds ⟨N, vertex, hard⟩ ⟨hn, unit, small⟩
  intro J _ edge distinct order size sparse θ hθ f test nonneg x accepts
  have bias : |4 * θ| ≤ 4 * (n : ℝ) ^ (-δ) := by rw [abs_mul, abs_of_pos four_pos]; linarith only [hθ]
  -- If the bound fails, then there is room for a threshold between the two means.
  by_contra! often
  have hx : 0 ≤ x := le_trans (by positivity) often.le
  obtain ⟨t, noticeable, above, below⟩ := thresholds x _ often
  have ht : 0 < t := lt_of_lt_of_le (by positivity) noticeable
  -- So the links reveal every hidden set that has more than `size a` vertices in each part `a`.
  obtain ⟨g, tests, reveals⟩ :=
    exists_reveals vertex order distinct nonneg test (bias.trans unit) hx (by positivity) ht accepts above below
  -- This contradicts Theorem 10.2.
  refine hard (4 * θ) t g bias noticeable (fun y => (tests y).mono small) fun S spread => reveals S fun a => ?_
  exact Nat.cast_lt.1 ((sparse a).trans_lt ((lt_add_one _).trans_le (spread a)))

end PlantedClique
