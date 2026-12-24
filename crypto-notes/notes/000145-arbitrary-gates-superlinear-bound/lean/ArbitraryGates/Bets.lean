import ArbitraryGates.Bets.HardLevel
import ArbitraryGates.Bets.Numbers
import ArbitraryGates.Function.Layout

/-! # From the correlation bound to the three models (Section 7)

In each model, εn bits of information about the input would leave only a small ordinary circuit. We bet on these bits,
and obtain a predictor that the correlation bound forbids.

| Model | The bet is on | Theorem | File |
|:-|:-|:-|:-|
| arbitrary gates | the values of the wide gates | `HasWires.lucky` | `Bets/WideGates` |
| common bits | the common bits, and how many copies reach each node | `HasProbes.lucky` | `Bets/CommonBits` |
| CNFs | a CNF, and a case of the sparsification lemma | `bet_on_cnf` | `Bets/CNFs` |

`Bets/Unpredictable` shows that a level without a predictor has no lucky circuit, and `Bets/HardLevel` compares the
sizes. This file chooses the level and writes it into the control string. -/

noncomputable section
namespace ArbitraryGates
open Complexity Filter Real Superlinear

theorem lt_six_mul_partLength (n : ℕ) : n < 6 * partLength n := by
  have : n / 3 < partLength n * 2 := Nat.lt_pow_succ_log_self one_lt_two _
  omega

namespace CorrelationBound

/-- Among the levels that fit into `n` bits, one is unpredictable for a power of log n gates per bit. It is hard in all
three models. -/
theorem exists_hard_level (h : CorrelationBound) : ∃ ε > 0, ∃ c > 0, ∃ L ≥ 2, L.isPowerOfTwo ∧ ∀ᶠ n : ℕ in atTop,
    ∃ j ≥ 1, 4 * addressLength L j ≤ Nat.log 2 (n / 3) ∧ ∀ T, len (Words L j T) = partLength n →
      NeedsManyWires (sortBlocks L j T) n c ∧ NeedsManyProbes (sortBlocks L j T) n ε c ∧
      NeedsManyCNFs (sortingForm L j T) n ε c := by
  obtain ⟨L, base, power, C, levels⟩ := h.exists_unpredictable
  obtain ⟨c, pos, small⟩ : ∃ c > (0 : ℝ), c * (9 * C + 1) = 1 := ⟨(9 * C + 1)⁻¹, by positivity, by field_simp⟩
  have room : ∀ᶠ n : ℕ in atTop, 4 * (⌈logb 2 n ^ c⌉₊ ^ 9 + 2) ^ C ≤ Nat.log 2 (n / 3) := by growth
  refine ⟨1 / (13 * L ^ 15), by positivity, c, pos, L, base, power, ?_⟩
  filter_upwards [room, eventually_manyWires base pos, eventually_manyProbes base pos, eventually_manyCNFs base pos]
    with n room wires probes cnfs
  obtain ⟨j, level, short, hard⟩ := levels (⌈logb 2 n ^ c⌉₊ ^ 9)
  refine ⟨j, level, by omega, fun T length => ?_⟩
  have long := length ▸ lt_six_mul_partLength n
  exact ⟨wires j T hard long, probes j T hard long, cnfs j T hard long⟩

/-- **The front page.** -/
theorem someBlockLengthIsHard (h : CorrelationBound) : SomeBlockLengthIsHard := by
  obtain ⟨ε, ε_pos, c, c_pos, L, base, power, levels⟩ := h.exists_hard_level
  refine ⟨ε, ε_pos, c, c_pos, L, base, power, ?_⟩
  filter_upwards [levels, eventually_ge_atTop 3] with n ⟨j, level, short, hard⟩ large
  obtain ⟨T, -, length, -⟩ := exists_layout power base level short
  have := Parts.three_parts_le large
  have := keys_le_words base j T
  exact ⟨j, level, T, by rw [len_prod, len_prod]; omega, hard T length⟩

/-- The hard level is a restriction of the explicit functions, so they are at least as hard. -/
theorem explicit_functions_hard (h : CorrelationBound) : ∃ ε > 0, ∃ c > 0, ∀ᶠ n in atTop,
    NeedsManyWires (sortingMap n) n c ∧ NeedsManyProbes (sortingMap n) n ε c ∧
    NeedsManyCNFs (sortingParity n) n ε c := by
  obtain ⟨ε, ε_pos, c, c_pos, L, base, power, levels⟩ := h.exists_hard_level
  refine ⟨ε, ε_pos, c, c_pos, levels.mono fun n ⟨j, level, short, hard⟩ => ?_⟩
  obtain ⟨T, -, length, input, wiring, restricts⟩ := exists_layout power base level short
  obtain ⟨wires, probes, cnfs⟩ := hard T length
  have withoutZ : IsProj fun x : Keys L j T × Words L j T => input (x.1, x.2, 0) := wiring.comp (by fun_prop)
  have sorts (x : Keys L j T × Words L j T) := (restricts x.1 x.2 0).1
  exact ⟨fun s h => wires s (h.restrict withoutZ (Parts.isProj_readBlocks 0) sorts),
    fun d h => probes d (h.restrict withoutZ (Parts.isProj_readBlocks 0) sorts),
    .of_threshold fun k m narrow light h =>
      (cnfs k m narrow light).2.2 (h.restrict wiring fun (s, X, Z) => (restricts s X Z).2)⟩

/-- **Theorem 1.1.** -/
theorem wireBound (h : CorrelationBound) : WireBound :=
  let ⟨_, _, c, c_pos, hard⟩ := h.explicit_functions_hard
  ⟨c, c_pos, hard.mono fun _ h => h.1⟩

/-- **Theorem 5.1.** -/
theorem commonBitsBound (h : CorrelationBound) : CommonBitsBound :=
  let ⟨ε, ε_pos, c, c_pos, hard⟩ := h.explicit_functions_hard
  ⟨ε, ε_pos, c, c_pos, hard.mono fun _ h => h.2.1⟩

/-- **Theorem 5.2.** -/
theorem cnfBound (h : CorrelationBound) : CNFBound :=
  let ⟨ε, ε_pos, c, c_pos, hard⟩ := h.explicit_functions_hard
  ⟨ε, ε_pos, c, c_pos, hard.mono fun _ h => h.2.2⟩

/-- The bound on the width in Theorem 5.2 outgrows every constant. -/
theorem oneExponentForAllWidths (h : CorrelationBound) : OneExponentForAllWidths := by
  obtain ⟨ε, ε_pos, c, c_pos, hard⟩ := h.cnfBound
  refine ⟨ε, ε_pos, fun k => ?_⟩
  filter_upwards [hard, eventually_width_allowed c_pos k] with n hard narrow m disjunction
  exact lt_of_not_ge fun few => (hard k m narrow few).1 disjunction

/-- **Corollary 1.2.** -/
theorem numberSortingBound (h : CorrelationBound) : NumberSortingBound := by
  obtain ⟨_, _, c, c_pos, L, base, power, levels⟩ := h.exists_hard_level
  let bits (l : ℕ) := 2 ^ l * ((128 * L + 4) * l)
  refine ⟨c, c_pos, 128 * L + 4, by omega, frequently_atTop.2 fun l₀ => ?_⟩
  have large : ∀ᶠ n : ℕ in atTop, 3 ≤ n ∧ bits l₀ < logb 2 n ^ c := by growth
  obtain ⟨n, ⟨j, level, short, hard⟩, three, large⟩ := (levels.and large).exists
  obtain ⟨T, blocks, length, -⟩ := exists_layout power base level short
  obtain ⟨l, l_pos, fits, wires⟩ := (hard T length).1.numbers (by omega) blocks (length ▸ Parts.three_parts_le three)
  refine ⟨l, le_of_not_ge fun small => large.not_ge ?_, fun s h => le_trans (by gcongr; simp) (wires s h)⟩
  -- No map needs more wires for each bit than it has bits, so the hard numbers grow with `n`.
  have quadratic := wires (bits l * bits l) ((hasWires_of_any _).mono (by lengths; rfl))
  rw [Nat.cast_mul (bits l)] at quadratic
  exact (le_of_mul_le_mul_left quadratic (by positivity)).trans (by unfold bits; gcongr)

end CorrelationBound
end ArbitraryGates
