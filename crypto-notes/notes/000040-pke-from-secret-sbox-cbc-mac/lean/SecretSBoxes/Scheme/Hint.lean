import SecretSBoxes.Scheme.Completeness
import SecretSBoxes.Scheme.HardCoreBit

/-!
# The second requirement makes the hint problem hard

This takes the place of Lemma 7.7. The paper starts from short labels and lengthens them with a generator. Here no
generator is needed: samples give labels of any length, and both they and the hard-core bit cost only a linear number of
gates in that length.
-/

noncomputable section
namespace SecretSBoxes
open Complexity Cryptography Filter Fintype

/-- A hard planted distribution with long labels rules out a solver of size `2 ^ L`. -/
theorem HardPlanted.not_solved {n m L Z : ℕ} (planted : HardPlanted n (m + m) ((m + m) * n) Z) (pos : 0 < n)
    (long : 18 * (L + 1) * n * n ≤ m) (room : (m * 2 ^ L) ^ 9 ≤ Z) : ¬ThreeXors.HintSolved m (m ^ 3) (2 ^ L) := by
  intro solved
  obtain ⟨R, I, _, _, μ, φ, few, short, small, hard⟩ := planted
  -- The number of copies.
  obtain ⟨ν, copies_eq⟩ : ∃ ν, ν = (L + 1) * (3 * n) := ⟨_, rfl⟩
  replace long : 6 * (ν * n) ≤ m := le_trans (le_of_eq (by rw [copies_eq]; ring)) long
  have ν_le : ν ≤ ν * n := Nat.le_mul_of_pos_right _ pos
  have n_le : 3 * n ≤ ν := copies_eq ▸ Nat.le_mul_of_pos_left _ L.succ_pos
  have fits : card (Fin ν × I) < m := by
    have := Nat.mul_le_mul_left ν few
    rw [card_prod, card_fin]
    omega
  have size (B : ℕ) (m_le : m ≤ B) (_ : 2 ^ L ≤ B) :
      card I * (B ^ 2 * (2 ^ L + 4 * (m * m) + 1) + (B ^ 2 + 2) ^ 3) ≤ B ^ 9 := by
    have : B ≤ B ^ 2 := Nat.le_self_pow two_ne_zero B
    generalize 2 ^ L = solver at *
    calc _ ≤ B * (B ^ 4 * (B ^ 2 + 4 * (B * B) + B ^ 2) + (B ^ 2 + B ^ 2) ^ 3) := by gcongr <;> omega
      _ = 14 * B ^ 7 := by ring
      _ ≤ B ^ 2 * B ^ 7 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  -- Some bit is slightly hard, its sum over the copies is very hard, and that sum becomes a hidden bit.
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 pos
  have B_pos : 0 < m * 2 ^ L := Nat.mul_pos (by omega) (Nat.two_pow_pos L)
  replace size := (size _ (Nat.le_mul_of_pos_right m (Nat.two_pow_pos L)) (Nat.le_mul_of_pos_left _ (by omega))).trans room
  obtain ⟨q, slightly_hard⟩ := exists_hard_bit (η := 1 / (6 * n)) (fun A small => hard A (small.mono size)) <| by
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith [(Nat.cast_le (α := ℝ)).2 few]
  have very_hard := (copies_hide_sum (slightly_hard.xor B_pos (by positivity) ν).unpredictable).new_bit fits
  -- But the solver guesses it.
  obtain ⟨A, A_small, guesses⟩ := guess_hidden_bit solved (withSum (Finset.univ ×ˢ {q}) m (copies ν μ))
    (labelsWithSum_circuit (Finset.univ ×ˢ {q}) (labelsOfCopies_circuit ν small) fits) (by rwa [card_option]) (by
      simp only [len_prod, len_fun, len_F2, card_fin, mul_one]
      linarith [Nat.mul_le_mul_left ν short, Nat.mul_le_mul_right m fits.le, Nat.mul_le_mul_right m long,
        Nat.mul_le_mul_right (m * m) (show 9 ≤ m by omega)]) none
  have decay : (1 - 2 * (1 / (6 * n)) : ℝ) ^ ν ≤ 1 / 2 ^ L / 2 := by
    rw [div_div, ← pow_succ, show (2 * (1 / (6 * n)) : ℝ) = 1 / (3 * n : ℕ) by push_cast; field_simp; norm_num]
    exact never_happens_le (by omega) copies_eq.ge
  have slack : (ν / (m * 2 ^ L : ℕ) : ℝ) ≤ 1 / 2 ^ L := by
    rw [div_le_div_iff₀ (Nat.cast_pos.2 B_pos) (by positivity), one_mul]
    exact_mod_cast Nat.mul_le_mul_right (2 ^ L) (show ν ≤ m by omega)
  have bound := guesses.trans (very_hard A A_small)
  rw [Nat.cast_pow, Nat.cast_ofNat] at bound
  linarith [show (0 : ℝ) < 1 / 2 ^ L by positivity]

/-- The hint problem with `2 ^ y` hidden bits is hard, for `2 ^ y` about a fixed power of `N`. -/
theorem hint_problem_is_hard (c : ℕ) : ∃ a : ℕ, 0 < a ∧ ∀ᶠ w in atTop, ∀ y L M Z, a * w ≤ y → y ≤ (a + 1) * w → L ≤ N w →
    N w ^ (a + c + 2) ≤ M → 2 ^ (a * (L + y)) ≤ Z → HardLabels c w M Z → Generic.HintIsHard y L := by
  refine ⟨2 * c + 9, by omega, (eventually_ge_atTop 1).mono fun w large y L M Z above below level enough room hard => ?_⟩
  have two_le : 2 ≤ N w := Nat.pow_le_pow_right two_pos large
  replace above : N w ^ (2 * c + 9) ≤ 2 ^ y := (pow_mul' 2 _ w).ge.trans (Nat.pow_le_pow_right two_pos above)
  replace below : 2 ^ y ≤ N w ^ (2 * c + 9 + 1) := (Nat.pow_le_pow_right two_pos below).trans (pow_mul' 2 _ w).le
  refine (hard (2 ^ y + 2 ^ y) (by positivity) (le_trans ?_ enough)).not_solved (pow_pos (N_pos w) c) (le_trans ?_ above) ?_
  all_goals generalize N w = x at *
  · calc _ = 2 * 2 ^ y * x ^ c := by ring
      _ ≤ x * x ^ (2 * c + 9 + 1) * x ^ c := Nat.mul_le_mul_right _ (Nat.mul_le_mul two_le below)
      _ = _ := by ring
  · have : 18 * (L + 1) ≤ x ^ 8 * x := le_trans (by omega) (Nat.mul_le_mul_right x (Nat.pow_le_pow_left two_le 8))
    calc _ ≤ x ^ 8 * x * x ^ c * x ^ c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
      _ = _ := by ring
  · rw [← pow_add, ← pow_mul', add_comm y]
    exact (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (by omega))).trans room

end SecretSBoxes
