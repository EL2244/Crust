import RandomWiring.Scheme.OneScheme
import RandomWiring.Scheme.Pads
import RandomWiring.Scheme.Settings
import RandomWiring.Scheme.Translation

/-!
# The proof of Proposition 8.13

For the security parameter `t` we run the general construction of Three XORs with a suitable index `(W, j, m)`. Its
correctness needs no hypothesis. It is secure if three hypotheses hold at each of the two scales `z = m` and `z = U m`.
The first two hold by Lemma 18.1, and the third one fails only if the number `(W + 1) z` is easy.

This folder uses some short names from the Lean of Three XORs. `eng` is its general construction, `HypI` lists the three
hypotheses at one scale, and `PadsI` is the first of them. `lv L` is the advantage that goes with the size `2 ^ L`,
`Sig.ka` is a constant of the construction, and `Bl G` is the space of the tables that ignore the variables in `G`.
-/

namespace RandomWiring.Scheme
open Filter Pke Pke.Keys Pke.IndependentFactors Pke.WeakPrfs.Lin Pke.GeneralProof

variable {c q ℓ W j m : ℕ}

theorem Suits.sq_le_cube (suits : Suits c q ℓ W j m) (two_le : 2 ≤ c) (m_pos : 0 < m) : ℓ ^ 2 ≤ m ^ 3 := by
  refine (Nat.pow_le_pow_iff_left (n := c) (by omega)).1 ?_
  calc (ℓ ^ 2) ^ c = (ℓ ^ c) ^ 2 := pow_right_comm ..
    _ ≤ (m ^ (c + 1)) ^ 2 := Nat.pow_le_pow_left suits.m_large 2
    _ ≤ (m ^ 3) ^ c := by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right m_pos (by omega)

theorem Suits.le_sq (suits : Suits c q ℓ W j m) (two_le : 2 ≤ c) (m_pos : 0 < m) : ℓ ≤ m ^ 2 := by
  refine (Nat.pow_le_pow_iff_left two_ne_zero).1 ((suits.sq_le_cube two_le m_pos).trans ?_)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right m_pos (by decide)

/-- If `ℓ ≤ m ^ 2`, then the level of security that the construction asks of its hypotheses is polynomial in `m`. -/
theorem level_polynomial (A C b : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ ℓ ≤ m ^ 2,
    ℓ ^ b ≤ 2 ^ m ∧ A * (ℓ ^ b + C * ℓ + ℓ) + ℓ ≤ m ^ (2 * (b + 1) + 1) := by
  filter_upwards [show ∀ᶠ m : ℕ in atTop, (m ^ 2) ^ b ≤ 2 ^ m by growth, eventually_gt_atTop (A * (C + 2))]
    with m exponential large ℓ le
  have pos : 0 < m ^ 2 := Nat.pow_pos (by omega)
  have power : ℓ ^ b ≤ (m ^ 2) ^ (b + 1) := (Nat.pow_le_pow_left le b).trans (Nat.pow_le_pow_right pos b.le_succ)
  have linear : ℓ ≤ (m ^ 2) ^ (b + 1) := le.trans (Nat.le_self_pow b.succ_ne_zero _)
  refine ⟨(Nat.pow_le_pow_left le b).trans exponential, ?_⟩
  rw [pow_succ m (2 * (b + 1)), pow_mul]
  generalize (m ^ 2) ^ (b + 1) = X at power linear
  calc A * (ℓ ^ b + C * ℓ + ℓ) + ℓ ≤ A * (X + C * X + X) + X := by gcongr
    _ = X * (A * (C + 2) + 1) := by ring
    _ ≤ X * m := Nat.mul_le_mul_left X large

/-- Proposition 8.13 with an integer exponent `b` and with logarithms rounded down. -/
theorem secure_unless_easy (noProperty : ¬NaturalPropertiesExist) (b : ℕ) :
    ∃ (γ : ℕ) (E : BitEncryption), ∀ᶠ t : ℕ in atTop, ∀ Z, 0 < Z → 3 * Z ≤ 2 ^ t.log2 ^ b →
      E.Correct t Z ∧ (¬E.Secure t Z → ∃ y, (t.log2 + 1) ^ 2 ≤ y ^ 3 ∧ y ≤ t.log2 ∧ Easy γ y) := by
  obtain ⟨c₀, A, large, construction, -⟩ := eng
  obtain ⟨c, two_le, hypotheses⟩ :=
    pads_and_function (mt naturalPropertiesExist noProperty) (γ := 2 * (b + 1) + 1) (by omega) large
  obtain ⟨index, q, q_pos, computed, suitable⟩ := exists_settings c₀ (c := c) (by omega)
  obtain ⟨E, C, scheme⟩ := exists_scheme_along construction index computed
  obtain ⟨m₀, late⟩ := eventually_atTop.1 ((hypotheses q q_pos).and (level_polynomial A C b))
  refine ⟨2 * (b + 1) + 1, E, ?_⟩
  filter_upwards [suitable, tendsto_log2.eventually_ge_atTop (m₀ ^ 2), eventually_ge_atTop 2]
    with t suits ℓ_large two Z pos small
  replace scheme := scheme t Z _ two pos small
  generalize t.log2 = ℓ at suits ℓ_large scheme ⊢
  generalize index t = i at suits scheme
  obtain ⟨⟨W, j, m⟩, setting, c₀_le⟩ := i
  replace suits : Suits c q ℓ W j m := suits
  have m_pos : 0 < m := lt_of_lt_of_le (by decide) (large.2.1.trans c₀_le)
  have m_large : m₀ ≤ m := (Nat.pow_le_pow_iff_left two_ne_zero).1 (ℓ_large.trans (suits.le_sq two_le m_pos))
  obtain ⟨rare, level⟩ := (late m m_large).2 ℓ (suits.le_sq two_le m_pos)
  obtain ⟨correct, secure⟩ := scheme rare
  refine ⟨correct, Not.imp_symm fun hard => secure ?_⟩
  have W_lt : W < U j := lt_of_lt_of_le suits.W_lt <| (Nat.le_self_pow two_ne_zero _).trans <|
    (Nat.le_mul_of_pos_left _ (by decide)).trans (ThreeXors.settings_have_room _ _ _ _ large setting).2
  have grows (z : ℕ) : z ≤ U j * z := Nat.le_mul_of_pos_left z (by omega)
  have time : U j ^ 2 * m ≤ ℓ := by rw [sq, mul_assoc]; exact suits.time
  replace level : A * (ℓ ^ b + C * ℓ + U j ^ 2 * m) + ℓ ≤ m ^ (2 * (b + 1) + 1) := by grw [time, level]
  -- The three hypotheses hold at every scale `z ≥ m` with `U z ≤ ℓ`.
  have scale (z L : ℕ) (level : L + ℓ ≤ m ^ (2 * (b + 1) + 1)) (m_le : m ≤ z) (le_ℓ : U j * z ≤ ℓ) :
      HypI Sig.ka W j z L := by
    have m_le_n := m_le.trans (grows z)
    obtain ⟨pads, function⟩ := (late _ (m_large.trans m_le_n)).1 W j z L setting suits.W_lt rfl
      (le_ℓ.trans suits.W_large) (by grw [le_ℓ, suits.m_large, m_le])
      (((Nat.add_le_add_left le_ℓ L).trans level).trans (Nat.pow_le_pow_left m_le_n _))
    have twice : 2 * m ≤ (W + 1) * z := Nat.mul_le_mul (Nat.succ_le_succ setting.1) m_le
    refine ⟨pads, function, fun solved => hard ⟨(W + 1) * z, ?_, (Nat.mul_le_mul_right z W_lt).trans le_ℓ, ?_⟩⟩
    · calc (ℓ + 1) ^ 2 ≤ (2 * ℓ) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (2 * m) ^ 3 := by rw [mul_pow, mul_pow]; exact Nat.mul_le_mul (by decide) (suits.sq_le_cube two_le m_pos)
        _ ≤ _ := Nat.pow_le_pow_left twice 3
    · refine hintSolved (Kdm.hintSolved_mono solved (Nat.two_pow_pos L) (Nat.pow_le_pow_right two_pos ?_))
      exact ((Nat.le_add_right L ℓ).trans level).trans (Nat.pow_le_pow_left (by omega) _)
  exact ⟨scale m _ level le_rfl ((grows _).trans suits.time), scale (U j * m) _ level (grows m) suits.time⟩

end RandomWiring.Scheme
