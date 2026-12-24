import NumberPartitioning.Scheme.Range
import NumberPartitioning.Partition.Shifting
import NumberPartitioning.Partition.CorrectionTerms
import NumberPartitioning.Partition.Reals
import NumberPartitioning.Background.Polynomial

/-!
# Building the partition (Section 5.4)

A solver with coefficients 0 and ±1 gives signed sums of any prescribed size (`Shifting`), and with enough trials it gives
them reliably (`CorrectionTerms`). These correct a greedy partition of the other numbers (`Signs`). All this takes place on
the leading `3m` digits of the numbers (`Reals`).
-/

namespace NumberPartitioning

/-- The numbers set aside for one correction term: two blocks of `N₀` for each of `16 m N₀²` trials. -/
abbrev TermPlaces (m N₀ : ℕ) : Type := Fin (16 * m * N₀ ^ 2) × (Fin N₀ ⊕ Fin N₀)

/-- A correction term misses its aim by at most `4 N₀ / 2 ^ m`, which is this many steps of the grid. -/
abbrev termError (m N₀ : ℕ) : ℕ := 2 * (2 * N₀ * 2 ^ (2 * m))

theorem Moderate.card_termPlaces_le {m B N₀ : ℕ} (sizes : Moderate m B) (short : N₀ ≤ B ^ 4) :
    Fintype.card (TermPlaces m N₀) ≤ B ^ 14 := by
  have := sizes.m_le
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  calc 16 * m * N₀ ^ 2 * (N₀ + N₀) ≤ 16 * B * (B ^ 4) ^ 2 * (B ^ 4 + B ^ 4) := by gcongr
    _ = 32 * B ^ 13 := by ring
    _ ≤ B ^ 14 := sizes.mul_pow_le_pow 32 13

/-- A correction term of any size up to `1/2` can be made, except with probability `4 ^ (-m)`, at the cost
`B ^ 31 poly(m)`. -/
theorem correction_terms (a : ℕ) : ∃ c : ℕ, ∀ {m B N₀ τ : ℕ} {q : Modulus m}, HasSolver q N₀ 1 (1 / 20) (B ^ 23 * m ^ a) →
    Moderate m B → N₀ ≤ B ^ 4 → 2 * τ ≤ 2 ^ (3 * m) →
      FindsSum (2 ^ (3 * m)) (TermPlaces m N₀) τ (termError m N₀) (1 - 1 / 2 ^ (2 * m)) (B ^ 31 * m ^ c) := by
  obtain ⟨c₁, one_trial⟩ := sum_of_prescribed_size
  obtain ⟨c₂, many_trials⟩ := repeating_trials
  apply Exists.intro
  intro m B N₀ τ q solver sizes short small
  have large := sizes.m_large
  have B_pos := sizes.pos
  have N₀_pos := solver.length_pos (by norm_num)
  have grid : 2 ^ (3 * m) = 2 ^ (2 * m) * 2 ^ m := by rw [← pow_add]; congr 1; omega
  have le_square : 2 ^ m ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right two_pos (by omega)
  have trial := one_trial (3 * m) (2 ^ (3 * m)) q N₀ _ (2 * N₀ * 2 ^ (2 * m)) τ (by omega) le_rfl (Nat.le_add_left _ _)
    (grid ▸ Nat.mul_le_mul (by have := sizes.mul_pow_le 20 4; omega) q.lt.le)
    (calc N₀ * 2 ^ (3 * m) ≤ N₀ * (2 ^ (2 * m) * (2 * q)) := by rw [grid]; gcongr; exact q.le_two_mul
      _ = _ := by ring)
    small (solver.mono le_rfl (Nat.le_add_right _ N₀))
  have places := sizes.card_termPlaces_le short
  rw [Fintype.card_prod, Fintype.card_fin] at places
  have blocks : 0 < Fintype.card (Fin N₀ ⊕ Fin N₀) := by simpa using N₀_pos
  have room : 2 * (B ^ 14 * 2 ^ (3 * m)) < 2 ^ (m + 3 * m) := by
    rw [← mul_assoc, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by have := sizes.mul_pow_le 3 14; have := Nat.pow_pos (n := 14) B_pos; omega)
      (Nat.two_pow_pos _)
  obtain ⟨F, size, reliable⟩ := many_trials (m + 3 * m) (16 * m * N₀ ^ 2) (2 * m) (B ^ 14) trial
    (le_of_eq (by push_cast; field_simp; ring)) (by omega) (Nat.pow_pos B_pos)
    ((Nat.le_mul_of_pos_right _ blocks).trans places) ((Nat.le_mul_of_pos_left _ (by positivity)).trans places) places room
  refine ⟨F, size.mono ?_, reliable⟩
  polynomial [short]

/-- The errors of the `3m` correction terms and of truncation come to at most `2 ^ (-m/2)`. -/
theorem Moderate.discrepancy_le {m B N₀ N : ℕ} (sizes : Moderate m B) (short : N₀ ≤ B ^ 4) (upper : N ≤ 2 ^ m) :
    (((1 + 3 * m * termError m N₀ : ℕ) + N) / 2 ^ (3 * m) : ℝ) ≤ 2 ^ (-(m / 2 : ℝ)) := by
  have steps : 1 + 3 * m * termError m N₀ + N ≤ 14 * B ^ 5 * 2 ^ (2 * m) := by
    have := sizes.m_le
    have unit : 2 ^ m ≤ B ^ 5 * 2 ^ (2 * m) :=
      (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos sizes.pos))
    calc _ ≤ B ^ 5 * 2 ^ (2 * m) + 3 * B * (2 * (2 * B ^ 4 * 2 ^ (2 * m))) + B ^ 5 * 2 ^ (2 * m) :=
          add_le_add (add_le_add (Nat.one_le_two_pow.trans unit) (by unfold termError; gcongr)) (upper.trans unit)
      _ = _ := by ring
  refine le_trans ?_ (sizes.div_le_half_bits (sizes.mul_pow_le_pow 14 5))
  rw [show 3 * m = 2 * m + m by omega, pow_add, ← div_div, ← show 3 * m = 2 * m + m by omega]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).2 (by exact_mod_cast steps)) (by positivity)

/-- Failed correction terms and the translation of the gates together have probability at most `2 ^ (-m)`. -/
theorem failures_le {m : ℕ} (large : 1000 ≤ m) :
    1 - 1 / 2 ^ m ≤ (1 - (3 * m : ℕ) * (1 / 2 ^ (2 * m)) - 1 / 2 ^ (2 * m) : ℝ) := by
  have linear : 3 * m + 1 ≤ 2 ^ m := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 4 := ⟨m - 4, by omega⟩
    have : j < 2 ^ j := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have : ((3 * m : ℕ) + 1 : ℝ) * (1 / 2 ^ (2 * m)) ≤ 2 ^ m * (1 / 2 ^ (2 * m)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast linear) (by positivity)
  rw [show (2 : ℝ) ^ m * (1 / 2 ^ (2 * m)) = 1 / 2 ^ m by rw [pow_mul']; field_simp] at this
  linarith

/-- **From relations to a partition.** A solver of size `B ^ 23 poly(m)` with coefficients 0 and ±1, on at most `B ^ 4`
numbers, gives a circuit of size `N poly(m)` that cancels `m / 2` bits among `N ≥ B ^ 35` uniform reals. -/
theorem building_the_partition (a : ℕ) : ∃ c : ℕ, ∀ {m B N₀ N : ℕ} {q : Modulus m},
    HasSolver q N₀ 1 (1 / 20) (B ^ 23 * m ^ a) → Moderate m B → N₀ ≤ B ^ 4 → B ^ 35 ≤ N → N ≤ 2 ^ m →
      CanPartition N (3 * m + 1) (N * m ^ c) (2 ^ (-(m / 2 : ℝ))) (1 - 1 / 2 ^ m) := by
  obtain ⟨c₁, terms⟩ := correction_terms a
  obtain ⟨c₂, sign⟩ := signing_the_list
  obtain ⟨c₃, total⟩ : ∃ c₃ : ℕ, ∀ {m Z N : ℕ}, 2 ≤ m → 1 ≤ N → Z ≤ N →
      3 * m * (Z * m ^ c₁) + N * (3 * m) ^ c₂ ≤ N * m ^ c₃ := by
    apply Exists.intro
    intro m Z N _ _ hZ
    polynomial [hZ]
  obtain ⟨c, to_reals⟩ := from_grid_to_reals c₃
  refine ⟨c, fun {m B N₀ N q} solver sizes short lower upper => ?_⟩
  have large := sizes.m_large
  have le_N {d : ℕ} (hd : d ≤ 35) : B ^ d ≤ N := (Nat.pow_le_pow_right sizes.pos hd).trans lower
  have N_pos : 1 ≤ N := le_N (Nat.zero_le _)
  have fits : 3 * m * Fintype.card (TermPlaces m N₀) ≤ N :=
    calc _ ≤ 3 * B * B ^ 14 := Nat.mul_le_mul (Nat.mul_le_mul_left 3 sizes.m_le) (sizes.card_termPlaces_le short)
      _ = 3 * B ^ 15 := by ring
      _ ≤ N := (sizes.mul_pow_le_pow 3 15).trans (le_N (by norm_num))
  have term (j : Fin (3 * m)) := terms (τ := 2 ^ (3 * m - (j + 1))) solver sizes short <| by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨F, size, often⟩ := sign N term (by omega) N_pos fits (upper.trans (Nat.pow_le_pow_right two_pos (by omega)))
  exact (to_reals ⟨F, size.mono (total (by omega) N_pos (le_N (by norm_num))), often⟩
    (by omega) N_pos upper).mono le_rfl le_rfl (sizes.discrepancy_le short upper) (failures_le large)

end NumberPartitioning
