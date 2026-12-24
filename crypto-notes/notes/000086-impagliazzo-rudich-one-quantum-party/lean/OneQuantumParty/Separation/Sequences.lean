import Shared.Cryptography.Asymptotics

/-! # Two facts about sparse sequences -/

namespace OneQuantumParty.Separation
open Filter Shared Cryptography
variable {b : ℕ → ℕ}

/-- If step `i` changes a function only from `b i` on, then the functions have a limit. -/
theorem exists_limit {β : ℕ → Type} (u : ℕ → ∀ n, β n) (hb : StrictMono b) (h : ∀ i, ∀ n < b i, u (i + 1) n = u i n) :
    ∃ v : ∀ n, β n, ∀ i, ∀ n < b i, v n = u i n := by
  have stable {i j n : ℕ} (le : i ≤ j) (hn : n < b i) : u j n = u i n := by
    induction le with
    | refl => rfl
    | step le ih => exact (h _ n (hn.trans_le (hb.monotone le))).trans ih
  refine ⟨fun n => u (n + 1) n, fun i n hn => ?_⟩
  rcases le_total i (n + 1) with le | le
  · exact stable le hn
  · exact (stable le (hb.id_le (n + 1))).symm

/-- If the blocks grow polynomially, then a negligible function of the start of the block is negligible. -/
theorem negligible_of_blocks {next : ℕ → ℕ} {ε δ : ℕ → ℝ} (hb : StrictMono b) (poly : PolyBounded next)
    (step : ∀ i, b (i + 1) = next (b i)) (small : Negligible δ)
    (h : ∀ i n, b i ≤ n → n < b (i + 1) → |ε n| ≤ δ (b i)) : Negligible ε := negligible_def.2 fun c => by
  obtain ⟨i, tiny⟩ := eventually_atTop.1 ((small.poly_mul (poly.pow c)).abs_le_inv_pow 0)
  filter_upwards [eventually_ge_atTop (b i), eventually_ge_atTop 1] with n large pos
  obtain ⟨j, le, lt⟩ : ∃ j, b j ≤ n ∧ n < b (j + 1) := by
    simpa using hb.exists_between_of_tendsto_atTop hb.tendsto_atTop
      (Nat.lt_add_one_of_le ((hb.monotone i.zero_le).trans large))
  have hj : i ≤ j := Nat.le_of_lt_succ (hb.lt_iff_lt.1 (large.trans_lt lt))
  have hn : (n : ℝ) ^ c ≤ (next (b j) ^ c : ℕ) := by exact_mod_cast Nat.pow_le_pow_left (step j ▸ lt.le) c
  rw [le_div_iff₀ (pow_pos (Nat.cast_pos.2 pos) c), mul_comm]
  calc (n : ℝ) ^ c * |ε n|
    _ ≤ (next (b j) ^ c : ℕ) * δ (b j) := mul_le_mul hn (h j n le lt) (abs_nonneg _) (Nat.cast_nonneg _)
    _ ≤ 1 := (le_abs_self _).trans (by simpa only [pow_zero, div_one] using tiny (b j) (le_trans hj (hb.id_le j)))

end OneQuantumParty.Separation
