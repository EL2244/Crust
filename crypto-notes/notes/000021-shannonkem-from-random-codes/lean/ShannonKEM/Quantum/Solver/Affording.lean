import ShannonKEM.Quantum.Solver.Success
/-!
# The solver stays within its budget

The arithmetic of one step. The solver looks for changes that show after about `1 / u` runs, and a
selection is good with probability `π`. It sets the price of a run to about `2 π u`. If `π u` is a little
more than `ln 2 / 2 N`, its search and its counts together take fewer than `N` runs.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver
set_option exponentiation.threshold 512
variable {ν : Type} [Fintype ν] {n batch : ℕ} {a π πc ε fail N u τ K ρ waste : ℝ}

/-- What a solver for `n` columns can resolve with `N` runs. Beside the search itself, it pays for the
longer walks of complete selections, for its counts, and for having only one instance. -/
structure Affords (n : ℕ) (π πc ε fail N u : ℝ) : Prop where
  columns : 2 ^ 17 ≤ n ∧ n ≤ 2 ^ 19
  good : 0 < π ∧ n * π ≤ 1 / 2 ^ 12
  complete : 0 ≤ πc ∧ πc ≤ 1 / 2 ^ 8
  errors : (1 / 2) ^ 400 ≤ ε ∧ 0 ≤ fail
  runs : 0 < N
  size : (353 / 1000 + 7 / 2 * πc + 280 * (n * π)) / N + (2 ^ 22 + 2 ^ 44 * πc) * (ε + fail) ≤ π * u

namespace Affords

theorem π_le (h : Affords n π πc ε fail N u) : π ≤ 1 / 2 ^ 29 := by
  have : (2 : ℝ) ^ 17 ≤ n := by exact_mod_cast h.columns.1
  linarith [mul_le_mul_of_nonneg_right this h.good.1.le, h.good.2]

theorem parts (h : Affords n π πc ε fail N u) :
    353 / 1000 + 7 / 2 * πc + 280 * (n * π) ≤ π * u * N ∧
      (2 ^ 22 + 2 ^ 44 * πc) * (ε + fail) ≤ π * u ∧ (1 / 2) ^ 378 ≤ π * u := by
  obtain ⟨-, ⟨π0, -⟩, ⟨πc0, -⟩, ⟨large, fail0⟩, N0, size⟩ := h
  have ε0 : 0 ≤ ε := le_trans (by positivity) large
  have first : 0 ≤ (353 / 1000 + 7 / 2 * πc + 280 * (n * π)) / N := by positivity
  have second := mul_nonneg πc0 (add_nonneg ε0 fail0)
  rw [← div_le_iff₀ N0]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem u_pos (h : Affords n π πc ε fail N u) : 0 < u :=
  pos_of_mul_pos_right ((pow_pos one_half_pos _).trans_le h.parts.2.2) h.good.1.le

/-- The solver's constants, for changes that show after `K` runs. -/
theorem exists_tuning (h : Affords n π πc ε fail N u) (a0 : 0 ≤ a) (τ0 : 0 < τ) (le_one : a + τ ≤ 1)
    (visible : a * (1 - a) + 2 * (1 - a) * τ ≤ K * τ ^ 2) (ρ0 : 0 ≤ ρ) (batch0 : 0 < batch)
    (small : u * K ≤ 127 / 100 ∧ ρ * (u * K * τ) ≤ 2 ∧ u * batch ≤ 2) :
    ∃ T : Tuning, T.α = a ∧ T.τ = τ ∧ T.K = K ∧ T.ρ = ρ ∧ T.batch = batch ∧
      T.price * (5026 / 10000 + 477 / 100 * πc) = 996 / 1000 * (π * u) ∧
      6982 / 10000 ≤ T.price * (T.batches * T.batch : ℕ) ∧ T.Below (2 ^ 400) ∧ T.runs n ≤ N := by
  obtain ⟨Kτ, K1⟩ := one_le_of_visible τ0 a0 le_one visible
  obtain ⟨walk, balance, unit⟩ := exists_walk a0 τ0 le_one ⟨Kτ, K1⟩
  obtain ⟨uK, uρ, ubatch⟩ := small
  obtain ⟨budget, -, large⟩ := h.parts
  obtain ⟨πc0, πc1⟩ := h.complete
  have π0 := h.good.1
  have π1 := h.π_le
  have u0 := h.u_pos
  have K0 := one_pos.trans_le K1
  obtain ⟨price, price0, hprice⟩ : ∃ price, 0 < price ∧
      price * (5026 / 10000 + 477 / 100 * πc) = 996 / 1000 * (π * u) :=
    ⟨996 / 1000 * (π * u) / (5026 / 10000 + 477 / 100 * πc), by positivity,
      div_mul_cancel₀ _ (by positivity)⟩
  have low : π * u ≤ price := by linarith only [hprice, price0, mul_le_mul_of_nonneg_left πc1 price0.le]
  have cheap {y c : ℝ} (y0 : 0 ≤ y) (hy : u * y ≤ c) : price * y ≤ c / 2 ^ 28 := by
    have high : price ≤ 2 * (π * u) := by linarith only [hprice, price0, mul_nonneg price0.le πc0]
    linarith only [mul_le_mul_of_nonneg_right high y0, hy,
      mul_le_mul_of_nonneg_right π1 (mul_nonneg u0.le y0)]
  have round {x : ℝ} (x0 : 0 ≤ x) : ∃ m : ℕ, x ≤ (m * batch : ℕ) ∧ (m * batch : ℕ) ≤ x + batch := by
    have pos : (0 : ℝ) < batch := Nat.cast_pos.2 batch0
    refine ⟨⌈x / batch⌉₊, ?_⟩
    rw [Nat.cast_mul, ← div_le_iff₀ pos, ← le_div_iff₀ pos, add_div, div_self pos.ne']
    exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (div_nonneg x0 pos.le)).le⟩
  obtain ⟨counts, c0, c1⟩ := round (show 0 ≤ 214 * K by positivity)
  obtain ⟨batches, b0, b1⟩ := round (show 0 ≤ 6982 / 10000 / price by positivity)
  have length := Nat.ceil_lt_add_one (show 0 ≤ 2 ^ 16 * K by positivity)
  refine ⟨{
    walk, batch, batches, counts, τ, K, price, ρ, le_one, visible, balance
    α := a, length := ⌈2 ^ 16 * K⌉₊, quit := 1 / (1 + ρ * (1 - walk.balance))
    threshold := ⌈(a + 4427 / 10000 * τ) * (counts * batch : ℕ)⌉₊
    α_nonneg := a0, τ_pos := τ0, ρ_nonneg := ρ0, batch_pos := batch0
    length_mem := ⟨Nat.le_ceil _, length.le.trans (by linarith only [K1])⟩
    quit_eq := rfl, counts_ge := c0, threshold_eq := rfl
    cheap := ⟨by linarith only [cheap K0.le uK],
      by linarith only [cheap (y := ρ * K * τ) (c := 2) (by positivity) (by linarith only [uρ])],
      (cheap (Nat.cast_nonneg _) ubatch).trans (by norm_num)⟩
    dear := by linarith only [mul_le_mul_of_nonneg_left Kτ price0.le, low, large] },
    rfl, rfl, rfl, rfl, rfl, hprice, (div_le_iff₀' price0).1 b0, ?_, ?_⟩
  · have short {m : ℕ} (hm : m ≤ 65537 * K + batch) : m ≤ 2 ^ 400 := by
      have : (1 / 2) ^ 349 ≤ u := by linarith only [large, mul_le_mul_of_nonneg_right π1 u0.le]
      refine (Nat.cast_le (α := ℝ)).1 ?_
      push_cast
      linarith only [mul_le_mul_of_nonneg_left hm u0.le, uK, ubatch,
        mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) m)]
    have : (0 : ℝ) ≤ batch := Nat.cast_nonneg _
    refine ⟨short ((Nat.cast_add ..).trans_le (unit.trans (by linarith only [K1, this]))),
      short (length.le.trans (by linarith only [K1, this])), le_trans (b := counts * batch) ?_
        (short (by linarith only [c1, K1]))⟩
    exact Nat.ceil_le.2 (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith only [le_one, τ0]))
  · have πu := mul_pos π0 u0
    have nπ : 0 ≤ n * π := by positivity
    have few : (2 : ℝ) ^ 17 ≤ n := by exact_mod_cast h.columns.1
    have search : π * u * (6982 / 10000 / price) = 6982 / 9960 * (5026 / 10000 + 477 / 100 * πc) := by
      rw [← mul_div_assoc, div_eq_iff price0.ne']
      linarith only [hprice]
    refine le_of_mul_le_mul_left (le_trans ?_ budget) πu
    generalize 6982 / 10000 / price = m at search b1
    simp only [Plan.runs]
    push_cast at b1 c1 ⊢
    linarith only [search, mul_le_mul_of_nonneg_left b1 πu.le, πc0, nπ,
      mul_le_mul_of_nonneg_left c1 (mul_nonneg nπ u0.le), mul_le_mul_of_nonneg_left uK nπ,
      mul_le_mul_of_nonneg_left ubatch nπ, mul_le_mul_of_nonneg_left ubatch π0.le,
      mul_le_mul_of_nonneg_right few π0.le]

/-- **A plan within the budget**, which succeeds whenever the mean gain of a selection is large enough. -/
theorem exists_plan (h : Affords (Fintype.card ν) π πc ε fail N u) (a0 : 0 ≤ a) (τ0 : 0 < τ)
    (le_one : a + τ ≤ 1) (visible : a * (1 - a) + 2 * (1 - a) * τ ≤ K * τ ^ 2) (ρ0 : 0 ≤ ρ)
    (batch0 : 0 < batch) (small : u * K ≤ 127 / 100 ∧ ρ * (u * K * τ) ≤ 2 ∧ u * batch ≤ 2)
    (waste0 : 0 ≤ waste) (trade : batch - 1 ≤ ρ * waste) :
    ∃ T : Plan, T.batch = batch ∧ T.Below (2 ^ 400) ∧ T.runs (Fintype.card ν) ≤ N ∧
      ∀ {Sel Ω : Type} [Finite Ω] [Nonempty Ω] (μ : Law Sel) {error : ν → Prop} {ideal : Sel → ℝ}
        {rate : Sel → Ω → ℝ} {resampled}, AccurateRates ε fail a error ideal rate resampled →
        (∀ σ, 0 ≤ ideal σ ∧ ideal σ ≤ 1) → μ.pr (fun σ => 0 < ideal σ - a) ≤ πc →
        π * u * (K * τ * (9991 / 10000 + 506 * μ.pr fun σ => Doubtful τ (ideal σ - a)) + 2 * waste) ≤
          μ.ex (fun σ => gain ρ τ (ideal σ - a)) →
        ∀ σ, 1 / 2 ≤ (unif Ω).ex fun ω => T.outputs μ σ (rate · ω) (resampled · ω) error := by
  obtain ⟨T, rfl, rfl, rfl, rfl, rfl, price, enough, short, runs⟩ :=
    h.exists_tuning a0 τ0 le_one visible ρ0 batch0 small
  refine ⟨T.toPlan, rfl, short, runs, fun {_ _ _ _} μ {_ ideal _ _} R mem rare worth => ?_⟩
  have ε0 : 0 ≤ ε := le_trans (by positivity) h.errors.1
  have F0 := μ.pr_nonneg fun σ => Doubtful T.τ (ideal σ - T.α)
  have K0 := T.K_pos
  have πu := mul_pos h.good.1 h.u_pos
  have unit := mul_pos πu (mul_pos K0 τ0)
  have rest := add_nonneg (mul_nonneg unit.le F0) (mul_nonneg πu.le waste0)
  have doubt := mul_nonneg unit.le F0
  have accurate := h.parts.2.1
  refine T.solver_succeeds R mem ε0 μ h.errors.2 h.columns rare rfl
    (by linarith only [worth, unit, rest, doubt]) ⟨?_, ?_⟩ waste0 trade ?_ enough
  · have : 2 ^ 22 * (ε + fail) ≤ π * u := by
      linarith only [accurate, mul_nonneg h.complete.1 (add_nonneg ε0 h.errors.2)]
    linarith only [mul_le_mul_of_nonneg_left this (mul_nonneg (Nat.cast_nonneg (Fintype.card ν)) K0.le),
      mul_le_mul_of_nonneg_right h.good.2 (mul_pos h.u_pos K0).le, small.1]
  · linarith only [worth, unit, rest, doubt, mul_le_mul_of_nonneg_left accurate (mul_pos K0 τ0).le]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left worth (by norm_num))
    have toll := T.toll_pos.le
    have doubt := mul_nonneg toll F0
    have wasted := mul_nonneg T.price_pos.le waste0
    rw [← mul_assoc, ← price]
    rw [Tuning.toll] at toll doubt ⊢
    linarith only [toll, doubt, wasted, mul_le_mul_of_nonneg_left h.complete.2 toll,
      mul_nonneg doubt h.complete.1, mul_nonneg wasted h.complete.1]

end Affords
end ShannonKEM.KEM.Solver
