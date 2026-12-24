import CliqueCounting.Algorithm.Grouping

/-! # The algorithm (Section 4), in any model of cost -/

namespace CliqueCounting

open Finset Grid

variable {α τ : ℝ} {R : ℕ → Type} [∀ n, CommRing (R n)] {M : Model α R}

/-- From any weights that the model has, it gets their `k`-clique sum within the budget. -/
def Model.Sums (M : Model α R) (k : ℕ) : Prop := ∀ e : ∀ n, VertexPair k n → R n, M.Has e → M.Has₀ fun n => cliqueSum (e n)

/-- **Proposition 4.1.** The budget has to cover two costs, that of the batches and that of the kept rows. The printed case is
`j = 1`, `r = 0`. In general, groups of `j` vertices are treated as single vertices, and each of `r` leftover vertices costs a
factor `n`. -/
theorem Model.Multiplies.sums (mul : M.Multiplies τ) (hτ : 2 ≤ τ) {δ : ℚ} (hδ : 0 < δ) (lt : δ < 1) {K : ℕ} (hK : 2 ≤ K) (j r : ℕ)
    (batches : j * (K * τ - (τ - 2 - δ)) + r ≤ α) (keptRows : j * (K * τ - η δ * (τ - 2)) + r ≤ α) : M.Sums (3 * K * j + r) := by
  intro e he
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hK
  push_cast at batches keptRows
  -- Divide a clique into `u`, `v`, `x`, `y` and `z`.
  obtain ⟨W, w, sum_eq⟩ := exists_weights he j (j * (K + 2) + r) (j * K) j (j * (K + 1)) (by ring)
  have size : Sizes α j (K + 2) r (fun n => Fin j → Fin n) (fun n => Fin (j * (K + 2) + r) → Fin n) (fun n => Fin (j * K) → Fin n)
      (fun n => Fin j → Fin n) (fun n => Fin (j * (K + 1)) → Fin n) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, r.cast_nonneg⟩ <;> exact (Dim.tuples _).mono (by push_cast; linarith)
  have crossTerms : j * ((K + 2 - 1) * τ + 2) ≤ α := by
    linarith [size.extra, mul_nonneg size.u.nonneg (show (0 : ℝ) ≤ δ by exact_mod_cast hδ.le)]
  -- Keep a few pairs `(u, v)` and batch the others. Then overcount, and subtract the excess.
  obtain ⟨m, P, hP⟩ := exists_batching hδ lt size.u (by linarith [size.y₁.nonneg, mul_le_mul_of_nonneg_left hτ size.z.nonneg])
  have main := has_mainTerm mul hτ size w hP (by linarith)
  have correction := has_correction mul hτ size w hP (η_pos hδ).le crossTerms keptRows
  exact (Has.sub main correction).congr fun n _ => (sum_eq n).trans ((W n).Φ_eq (P n))

/-- Whenever the black box has an exponent `τ ≥ 2 + γ`, in any model, the algorithm saves `ε` in the exponent. -/
def Saves (γ ε : ℝ) : Prop :=
  ∀ ⦃α τ : ℝ⦄ ⦃R : ℕ → Type⦄ [∀ n, CommRing (R n)] ⦃M : Model α R⦄, M.Multiplies τ → 2 + γ ≤ τ →
    ∀ ⦃K : ℕ⦄, 2 ≤ K → ∀ j r : ℕ, j * (K * τ - ε) + r ≤ α → M.Sums (3 * K * j + r)

/-- The choice of parameters in the proof of Theorem 1.2: `δ ≤ γ / 2` and `ε = η γ`. -/
theorem saves {γ : ℝ} {δ : ℚ} (hδ : 0 < δ) (lt : δ < 1) (half : δ ≤ γ / 2) : Saves γ (η δ * γ) := by
  intro α τ R _ M mul hτ K hK j r budget
  have hγ : 0 ≤ γ := by linarith [(Rat.cast_pos (K := ℝ)).2 hδ]
  have le := mul_le_mul_of_nonneg_right (η_lt_half hδ lt).le hγ
  have := mul_le_mul_of_nonneg_left (show γ ≤ τ - 2 by linarith) (η_pos hδ).le
  refine mul.sums (by linarith) hδ lt hK j r (le_trans ?_ budget) (le_trans ?_ budget) <;>
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) j.cast_nonneg) le_rfl

theorem exists_parameter {γ : ℝ} (hγ : 0 < γ) : ∃ δ : ℚ, 0 < δ ∧ δ < 1 ∧ δ ≤ γ / 2 := by
  obtain ⟨δ, pos, small⟩ := exists_rat_btwn (lt_min one_pos (half_pos hγ))
  exact ⟨δ, by exact_mod_cast pos, by exact_mod_cast (lt_min_iff.1 small).1, (lt_min_iff.1 small).2.le⟩

theorem exists_saving {γ : ℝ} (hγ : 0 < γ) : ∃ ε, 0 < ε ∧ ε ≤ γ ∧ Saves γ ε :=
  let ⟨_, hδ, lt, half⟩ := exists_parameter hγ
  ⟨_, mul_pos (η_pos hδ) hγ, mul_le_of_le_one_left hγ.le (by linarith [η_lt_half hδ lt]), saves hδ lt half⟩

/-- The case of `3K`-cliques, with no grouping. -/
theorem Saves.sums {γ ε : ℝ} (h : Saves γ ε) (mul : M.Multiplies τ) (hτ : 2 + γ ≤ τ) {K : ℕ} (hK : 2 ≤ K)
    (budget : K * τ - ε ≤ α) : M.Sums (3 * K) := by
  simpa using h mul hτ hK 1 0 (by simpa using budget)

/-- **Remark 5.1.** A `k`-clique is a `6`-clique of groups of `k / 6` vertices, with at most five vertices left over. This costs
less than `n ^ ((a / 6 + s) k)` for large `k`, if `6`-cliques cost `n ^ a`. -/
theorem eventually_grouped {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) :
    ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ k / 6 ∧ (k / 6 : ℕ) * a + (k % 6 : ℕ) < (a / 6 + s) * k := by
  filter_upwards [Filter.eventually_ge_atTop 6, tendsto_natCast_atTop_atTop.eventually_gt_atTop (5 / s)] with k six large
  rw [div_lt_iff₀ hs] at large
  have groups : (6 * (k / 6 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.mul_div_le k 6
  have leftover : ((k % 6 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast show k % 6 ≤ 5 by omega
  exact ⟨by omega, by linarith [mul_le_mul_of_nonneg_right groups ha]⟩

end CliqueCounting
