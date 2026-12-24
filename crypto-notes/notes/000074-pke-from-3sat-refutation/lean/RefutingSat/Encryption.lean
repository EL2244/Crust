import RefutingSat.Encryption.Parameters
import RefutingSat.Encryption.QuasiPolynomial
import RefutingSat.Translation.Hints
import ThreeXors.ExplicitGeneralTheorem
import ThreeXors.Paper.Translation.Conclusions
import ThreeXors.Paper.Translation.GateLists

/-!
# Encryption from refutation and the hint problem (Theorem 9.1)

The scheme is that of *Three XORs*, and so is its security theorem. It has three conditions.

    refutation is hard ─→ the forger's cipher ─→ a chain of ciphers ─┬──────────────────→ (Shallow)
                                                                     ↓
    the hint problem is hard ─┬─→ a garbled puzzle ─→ a generator with many seeds ─→ (Pads)
                              └─────────────────────────────────────────────────────────→ (Hint)
-/

noncomputable section
namespace RefutingSat
open Cryptography Filter
open Generic hiding HintIsHard

/-- **Proposition 9.4.** In some setting, the two assumptions at the levels `ℓ` give the hypothesis of the general
construction. Lengths and levels change by constant factors. -/
theorem exists_setting (k : ℕ) {D κ : ℕ} (c₀ : ℕ) (D_pos : 0 < D) (κ_pos : 0 < κ) :
    ∃ W j, Setting c₀ W j ∧ ∃ F > 0, ∃ P, ∀ ℓ : ℕ → ℕ, Monotone ℓ → (∀ᶠ v in atTop, Assumed k D P (ℓ v) v) →
      ∀ᶠ z : ℕ in atTop, ∀ L, F * (L + z) ≤ ℓ (z / F) → Hypothesis κ W j z L := by
  obtain ⟨x, x_pos, objects⟩ := matrix_and_function k D_pos
  obtain ⟨e₀, objects⟩ := eventually_atTop.1 objects
  obtain ⟨j₀, pads⟩ := ThreeXors.matrix_gives_pads κ c₀ x κ_pos x_pos
  obtain ⟨j, def_j⟩ : ∃ j, j₀ + e₀ = j := ⟨_, rfl⟩
  obtain ⟨setting, z₀, pads⟩ := pads j (by omega)
  have E_pos : 0 < E κ := by unfold E; cases segments κ <;> simp [exponent]
  obtain ⟨F, F_pos, P, objects⟩ := objects (E κ * j + 3) (by have := Nat.le_mul_of_pos_left j E_pos; omega)
  refine ⟨_, j, setting, F * 2 ^ j, by positivity, P, fun ℓ monotone assumed => ?_⟩
  obtain ⟨v₀, assumed⟩ := eventually_atTop.1 assumed
  filter_upwards [objects, eventually_ge_atTop z₀, eventually_ge_atTop (v₀ * (F * 2 ^ j))]
    with z objects above large L level
  rw [← Nat.le_div_iff_mul_le (by positivity)] at large
  have scaled (i : ℕ) : i ≤ 2 ^ j * i := Nat.le_mul_of_pos_left i (Nat.two_pow_pos j)
  have available (v) (le : z / F ≤ v) : Assumed k D P (F * (L + 2 ^ j * z)) v :=
    have le := (Nat.div_le_div_left (Nat.le_mul_of_pos_right F (Nat.two_pow_pos j)) F_pos).trans le
    (assumed v (by omega)).mono (le_trans (by linarith [scaled (F * L)]) (level.trans (monotone le)))
  obtain ⟨⟨K, few, matrix⟩, function⟩ := objects (U κ j * z) _ (by rw [U]; ring) (le_add_left (scaled z)) available
  exact ⟨pads z above K L few matrix,
    function _ (Nat.le_mul_of_pos_left z setting.1) _ (Nat.mul_le_mul_left x (by omega)) L (by omega),
    hintIsHard_iff.1 ((available _ ((Nat.div_le_self z F).trans (Nat.le_mul_of_pos_left z (Nat.succ_pos _)))).mono
      (le_trans (by omega) (Nat.le_mul_of_pos_left _ F_pos))).hints⟩

private theorem two_pow_div_le {δ : ℝ} {r : ℕ} (small : 1 / (r : ℝ) ≤ δ) (v : ℕ) :
    ((2 ^ (v / r) : ℕ) : ℝ) ≤ (2 ^ v) ^ δ := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.cast_div_le.trans (by rw [div_eq_mul_one_div]; gcongr))

variable {k κ c₀ : ℕ} {ε δ : ℝ}

/-- The same, from the hypotheses as the theorem states them. In each of its cases it remains to choose the levels. -/
theorem exists_setting_of_hard (k c₀ : ℕ) (ε_pos : 0 < ε) (κ_pos : 0 < κ) :
    ∃ W j, Setting c₀ W j ∧ ∃ F > 0, ∃ P : ℕ, ∀ {size : ℝ → ℝ} (ℓ : ℕ → ℕ), Monotone ℓ →
      HardInSomeModel k (· ^ (1 + ε)) size → HintsAreHard ℓ →
      (∀ᶠ v : ℕ in atTop, 2 ^ ℓ v ≤ size (2 ^ v)) → (∀ᶠ v : ℕ in atTop, ℓ v ^ P ≤ 2 ^ v) →
      ∀ᶠ z : ℕ in atTop, ∀ L, F * (L + z) ≤ ℓ (z / F) → Hypothesis κ W j z L := by
  obtain ⟨D, sparse⟩ := exists_nat_one_div_lt ε_pos
  obtain ⟨W, j, setting, F, F_pos, P, hypothesis⟩ := exists_setting k c₀ D.succ_pos κ_pos
  refine ⟨W, j, setting, F, F_pos, P, fun {size} ℓ monotone refutation hints below modest => hypothesis ℓ monotone ?_⟩
  filter_upwards [refutation.hard, hints, below, modest] with v hard hints below modest
  refine ⟨modest, hard _ _ ?_ (by exact_mod_cast below), hints⟩
  rw [pow_add, Nat.cast_mul, Real.rpow_add (by positivity), Real.rpow_one, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (two_pow_div_le (by exact_mod_cast sparse.le) v) (by positivity)

private theorem two_pow_le_rpow {n : ℝ} {ℓ : ℕ} (le : ℓ ≤ n) : (2 : ℝ) ^ ℓ ≤ 2 ^ n := by
  simpa using Real.rpow_le_rpow_of_exponent_le one_le_two le

/-- In one setting, the hypothesis of the general construction holds at the two kinds of level of Theorem 7.7. -/
theorem exists_setting_at_levels (k c₀ : ℕ) (ε_pos : 0 < ε) (κ_pos : 0 < κ) : ∃ W j, Setting c₀ W j ∧
    ((∀ c : ℕ, HardInSomeModel k (· ^ (1 + ε)) fun n => n ^ c) → HintsArePolynomiallyHard →
      ∀ q, ∀ᶠ z in atTop, Hypothesis κ W j z (q * z)) ∧
    ∀ δ > (0 : ℝ), (HardInSomeModel k (· ^ (1 + ε)) fun n => 2 ^ n ^ δ) → HintsAreSubexponentiallyHard →
      ∃ r > 0, ∀ᶠ z in atTop, Hypothesis κ W j z (2 ^ (z / r)) := by
  obtain ⟨W, j, setting, F, F_pos, P, holds⟩ := exists_setting_of_hard k c₀ ε_pos κ_pos
  refine ⟨W, j, setting, fun refutation hints q => ?_, fun δ δ_pos refutation ⟨r, r_pos, hints⟩ => ?_⟩
  · generalize def_C : 2 * F * F * (q + 1) = C
    filter_upwards [holds (C * ·) (fun _ _ => Nat.mul_le_mul_left C) (refutation C) (hints C)
      (.of_forall fun v => (pow_mul' ..).le) (by growth), eventually_ge_atTop F] with z holds large
    have : z ≤ 2 * F * (z / F) := by
      linarith [Nat.lt_mul_div_succ z F_pos, Nat.le_mul_of_pos_right F (Nat.div_pos large F_pos)]
    exact holds _ (by subst def_C; linarith [Nat.mul_le_mul_left (F * (q + 1)) this])
  obtain ⟨s, root⟩ := exists_nat_one_div_lt δ_pos
  obtain ⟨R, def_R⟩ : ∃ R, r + (s + 1) + P = R := ⟨_, rfl⟩
  have lower {r} (pos : 0 < r) (le : r ≤ R) (v : ℕ) : 2 ^ (v / R) ≤ 2 ^ (v / r) :=
    Nat.pow_le_pow_right two_pos (Nat.div_le_div_left le pos)
  have pos : 0 < F * R * 2 := by subst def_R; positivity
  refine ⟨F * R * 2, pos, ?_⟩
  have square (a : ℕ) : ∀ᶠ u : ℕ in atTop, F * (2 ^ u + a * (u + 1)) ≤ 2 ^ (2 * u) := by growth
  obtain ⟨u₀, square⟩ := eventually_atTop.1 (square (F * R * 2))
  filter_upwards [holds (fun v => 2 ^ (v / R)) (fun _ _ le => Nat.pow_le_pow_right two_pos (Nat.div_le_div_right le))
    refutation (Eventually.mono hints fun v h => h.mono (lower r_pos (by omega) v))
    (.of_forall fun v => two_pow_le_rpow ((Nat.cast_le.2 (lower s.succ_pos (by omega) v)).trans
      (two_pow_div_le (by exact_mod_cast root.le) v)))
    (.of_forall fun v => (pow_mul ..).symm.trans_le
      (Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ (by omega)).trans (Nat.div_mul_le_self v R)))),
    eventually_ge_atTop (u₀ * (F * R * 2))] with z holds large
  refine holds _ (le_trans (Nat.mul_le_mul_left F (Nat.add_le_add_left (Nat.lt_mul_div_succ z pos).le _))
    ((square _ ((Nat.le_div_iff_mul_le pos).2 large)).trans (Nat.pow_le_pow_right two_pos ?_)))
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  exact Nat.mul_div_le ..

/-- **Theorem 9.1(a),** against polynomial size. -/
theorem polynomial_case (general : ForFixedSetting κ c₀) (κ_pos : 0 < κ) (ε_pos : 0 < ε)
    (refutation : ∀ c : ℕ, HardInSomeModel k (· ^ (1 + ε)) fun n => n ^ c) (hints : HintsArePolynomiallyHard) :
    CCAEncryptionExists Polynomially :=
  have ⟨W, j, setting, holds, _⟩ := exists_setting_at_levels k c₀ ε_pos κ_pos
  Bridges.encryption_polynomial ((general W j setting).1 fun q => eventually_atTop.1 (holds refutation hints q)).1

/-- **Theorem 9.1(a),** against subexponential size. -/
theorem subexponential_case (general : ForFixedSetting κ c₀) (κ_pos : 0 < κ) (ε_pos : 0 < ε) (δ_pos : 0 < δ)
    (refutation : HardInSomeModel k (· ^ (1 + ε)) fun n => 2 ^ n ^ δ) (hints : HintsAreSubexponentiallyHard) :
    SubexponentialConclusion :=
  have ⟨W, j, setting, _, holds⟩ := exists_setting_at_levels k c₀ ε_pos κ_pos
  have ⟨r, pos, holds⟩ := holds δ δ_pos refutation hints
  have h : Subexp := (general W j setting).2 r pos (eventually_atTop.1 holds)
  ⟨h.2.2.2.onDescriptions.for_gate_lists, Bridges.encryption_exponential h.1⟩

/-- A constant factor in the length does not change the exponent of the level. -/
private theorem smaller_exponent {β γ : ℝ} {F : ℕ} (C : ℕ) (one : 1 < β) (lt : β < γ) (F_pos : 0 < F) :
    ∀ᶠ z : ℕ in atTop, F * (C * (z : ℝ) ^ β + z) ≤ ⌊((z / F : ℕ) : ℝ) ^ γ⌋₊ := by growth

private theorem quasi_polynomial_le {γ : ℝ} (one : 1 < γ) (δ_pos : 0 < δ) :
    ∀ᶠ v : ℕ in atTop, ⌊(v : ℝ) ^ γ⌋₊ ≤ ((2 : ℝ) ^ v) ^ δ := by growth

/-- **Theorem 9.1(b).** -/
theorem quasi_polynomial_case (construction : Construction κ c₀) (κ_pos : 0 < κ) (ε_pos : 0 < ε) (δ_pos : 0 < δ)
    (refutation : HardInSomeModel k (· ^ (1 + ε)) fun n => 2 ^ n ^ δ) (γ : ℝ) (one : 1 < γ)
    (hints : HintsAreHardAtExponent γ) (β : ℝ) (lt : β < γ) : CCAEncryptionExists (AtExponent β) := by
  obtain ⟨W, j, setting, F, F_pos, P, holds⟩ := exists_setting_of_hard k c₀ ε_pos κ_pos
  have modest : ∀ᶠ v : ℕ in atTop, ⌊(v : ℝ) ^ γ⌋₊ ^ P ≤ 2 ^ v := by growth
  obtain ⟨β', above, below⟩ := exists_between (max_lt one lt)
  obtain ⟨one', le⟩ := max_lt_iff.1 above
  refine encryption_at_exponent construction setting one'.le le.le fun C => ?_
  filter_upwards [holds (fun v => ⌊(v : ℝ) ^ γ⌋₊)
    (fun _ _ le => Nat.floor_le_floor (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 le) (by linarith)))
    refutation hints ((quasi_polynomial_le one δ_pos).mono fun _ => two_pow_le_rpow) modest,
    smaller_exponent C one' below F_pos] with z holds room L level
  refine holds L (Nat.cast_le.1 (le_trans ?_ room))
  rw [Nat.cast_mul, Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (by linarith) F.cast_nonneg

/-- **Theorem 9.1(a), (b),** from the security theorem of *Three XORs*. -/
theorem encryption_from_refutation_and_hints : EncryptionFromRefutationAndHints := by
  obtain ⟨κ, c₀, large, construction, general, -⟩ := ThreeXors.pads_give_public_keys
  exact fun k ε ε_pos => ⟨polynomial_case general large.1 ε_pos, fun δ δ_pos refutation =>
    ⟨subexponential_case general large.1 ε_pos δ_pos refutation,
      quasi_polynomial_case construction large.1 ε_pos δ_pos refutation⟩⟩

end RefutingSat
