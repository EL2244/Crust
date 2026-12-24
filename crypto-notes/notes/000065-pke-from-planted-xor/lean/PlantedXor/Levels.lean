import PlantedXor.Scheme

/-!
# Polynomial security, small weight and subexponential security (Corollary 10.4(a), Remark 10.7(a) and (c))

All three follow from the concrete bounds. The secrets of the scheme need no more ones than the assumption has summands,
which may be as few as `log M`. And the loss is polynomial, so subexponential hardness gives subexponential security.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter

variable {δ : ℝ}

theorem LooksUniform.mono {n J t r S S' : ℕ} {ε ε' : ℝ} (h : LooksUniform n J t r S ε) (size : S' ≤ S) (le : ε ≤ ε') :
    LooksUniform n J t r S' ε' :=
  ⟨Indist.mono h.noisyRows size le, fun μ => Indist.mono (h.keyAndCiphertext μ) size le,
    fun K many few => Indist.mono (h.minRank K many few) size le⟩

/-- The tables in the hypothesis of Theorem 10.1 have at most `n` strings, and at least a fixed root of `n`. -/
theorem eventually_tableSize_between {γ : ℝ} (pos : 0 < δ) (lt : δ < 1) (hγ : 0 < γ) : ∃ c, ∀ᶠ n : ℕ in atTop, ∀ w : ℕ,
    (n : ℝ) ^ (γ / 2) ≤ 2 ^ w → 2 ^ w ≤ (n : ℝ) ^ (δ / 2) → n ≤ tableSize δ w ^ (c + 1) ∧ tableSize δ w ≤ n := by
  obtain ⟨c, large⟩ := exists_nat_ge (2 / γ)
  rw [div_le_iff₀ hγ] at large
  refine ⟨c, ?_⟩
  have room : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (δ / 2) * 2 ^ δ ≤ (n : ℝ) ^ δ := by growth
  filter_upwards [room, eventually_gt_atTop 0] with n room hn w long short
  refine ⟨le_pow_of_rpow_le hn (long.trans (mod_cast length_le_tableSize pos lt w)) (by push_cast; linarith), ?_⟩
  have rounded : ⌈w / δ⌉₊ * δ ≤ w + δ := by
    grw [Nat.ceil_lt_add_one (by positivity), add_mul, div_mul_cancel₀ _ pos.ne', one_mul]
  rw [← Nat.cast_le (α := ℝ), ← Real.rpow_le_rpow_iff (by positivity) (by positivity) pos]
  calc (tableSize δ w : ℝ) ^ δ = (2 : ℝ) ^ (⌈w / δ⌉₊ * δ) := by simp [tableSize, Real.rpow_natCast_mul]
    _ ≤ (2 : ℝ) ^ (w + δ) := Real.rpow_le_rpow_of_exponent_le one_le_two rounded
    _ ≤ (n : ℝ) ^ δ := by grw [Real.rpow_add two_pos, Real.rpow_natCast, short, room]

/-- If `M` is one of the table sizes, then some number of summands up to `k M` is hard for it. -/
def HardWith (δ : ℝ) (k : ℕ → ℕ) (M S : ℕ) (ε : ℝ) : Prop :=
  ∀ w, M = tableSize δ w → ∃ t ≤ k M, DecisionHard (2 ^ w) M t S ε

theorem monotonic_hardWith (δ : ℝ) (k : ℕ → ℕ) : Monotonic (HardWith δ k) :=
  fun _ _ _ _ _ h size le w eq => (h w eq).imp fun _ h => ⟨h.1, Indist.mono h.2 size le⟩

theorem monotonic_size_le (B : ℕ → ℝ) : Monotonic fun n S _ => S ≤ B n :=
  fun _ _ _ _ _ h size _ => (Nat.cast_le.2 size).trans h

/-- At either level, the attacker may be taken to have any given subexponential size. -/
theorem level_size_le (L : Level) [L.IsStandard] {a : ℝ} (pos : 0 < a) : L fun n S _ => S ≤ (2 : ℝ) ^ (n : ℝ) ^ a := by
  refine Level.of_subexponential ⟨a, pos, .of_forall fun n => ?_⟩ (monotonic_size_le _)
  simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le (Real.rpow_nonneg n.cast_nonneg a))

/-- **Corollary 10.4(a).** -/
theorem polynomial_security : PolynomialSecurity := by
  intro δ pos lt
  obtain ⟨γ, C, hγ, small, concrete⟩ := concrete_security δ pos lt
  obtain ⟨c, tables⟩ := eventually_tableSize_between pos lt hγ
  refine ⟨γ / 4, γ, (c + 1) * (C + 1), by positivity, by linarith, hγ, small, fun k hard => ?_⟩
  obtain ⟨w₀, hard⟩ := eventually_atTop.1 hard
  have long : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ w₀ ≤ (n : ℝ) ^ (γ / 2) := by growth
  filter_upwards [concrete, tables, long, level_size_le Polynomially (half_pos hγ) (C + k + 1), eventually_ge_atTop 2]
    with n concrete tables long bounded two J t r range heavy
  have hn : 0 < n := by omega
  have twice : n ^ (C + k) * 2 ≤ n ^ (C + k + 1) := Nat.mul_le_mul_left _ two
  have first : n ^ C ≤ n ^ (C + k) := Nat.pow_le_pow_right hn (by omega)
  have second : n ^ k ≤ n ^ (C + k) := Nat.pow_le_pow_right hn (by omega)
  have third := Nat.pow_pos (n := C + k) hn
  refine (concrete J t r (n ^ (C + k + 1)) range (by omega) bounded fun w lower upper => ?_).mono
    (show n ^ k ≤ _ by omega) ?_
  · obtain ⟨many, few⟩ := tables w lower upper
    obtain ⟨t', le, hard⟩ := hard w ((pow_le_pow_iff_right₀ one_lt_two).1 (long.trans lower))
    have beats : n ^ (C + k + 1) ≤ tableSize δ w ^ ((c + 1) * (C + 1) * (k + 1)) := by
      rw [mul_assoc, pow_mul]
      exact (Nat.pow_le_pow_right hn (by nlinarith)).trans (Nat.pow_le_pow_left many _)
    have light := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 few) (by positivity : 0 ≤ γ / 4)
    exact ⟨t', Nat.cast_le.1 (le.trans (light.trans heavy)),
      Indist.mono hard beats (one_div_le_one_div_of_le (by positivity) (mod_cast beats))⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (pow_add n C k).ge.trans (by omega)

/-- **Remark 10.7(a) and (c).** Let the level `L` be `Polynomially` or `Subexponentially`. If planted XOR is hard at that
level with at most `k M` summands, then Theorems 10.1 to 10.3 hold at that level, for secrets with that many ones.
This says nothing unless `k n` stays below `n ^ (γ / 2)`, the largest weight in the range. -/
theorem security_at_level (pos : 0 < δ) (lt : δ < 1) : ∃ γ : ℝ, 0 < γ ∧ γ < δ / 34 ∧
    ∀ (L : Level) [L.IsStandard] (k : ℕ → ℕ), L (HardWith δ k) →
      L fun n S ε => ∀ J t r, InRange δ γ n J t r → (∀ M ≤ n, k M ≤ t) → LooksUniform n J t r S ε := by
  obtain ⟨γ, C, hγ, small, concrete⟩ := concrete_security δ pos lt
  obtain ⟨c, tables⟩ := eventually_tableSize_between pos lt hγ
  refine ⟨γ, hγ, small, fun L _ k hard => ?_⟩
  -- The problem is hard for all large tables at once.
  let Hard (n : ℕ) (M : {M // n ≤ M ^ (c + 1)}) := HardWith δ k M.1
  have (n : ℕ) : Nonempty {M // n ≤ M ^ (c + 1)} := ⟨n, Nat.le_self_pow c.succ_ne_zero n⟩
  have each := monotonic_hardWith δ k
  have all : Monotonic fun n S ε => ∀ M, Hard n M S ε := fun _ _ _ _ _ h size le M => each (h M) size le
  have everywhere := Level.forall_of_seq (L := L) (P := Hard) (fun M => Level.comp hard each (.of_forall fun n => (M n).2))
    fun M => each.comp fun n => (M n).1
  -- Hardness at the size `S ^ (C + 2)` makes up for the loss.
  refine Level.of_reduces (Level.and everywhere (level_size_le L (half_pos hγ)) all (monotonic_size_le _))
    (.intro (all.and (monotonic_size_le _))
      (fun _ _ _ _ _ h size le J t r range heavy => (h J t r range heavy).mono size le) (C + 2) ?_)
  filter_upwards [concrete, tables, eventually_ge_atTop 2]
    with n concrete tables two S large ⟨hard, bounded⟩ J t r range heavy
  have loss : n ^ C * S ≤ S ^ (C + 1) := Nat.mul_le_mul_right S (Nat.pow_le_pow_left large C)
  have twice : S ^ (C + 1) * 2 ≤ S ^ (C + 2) := Nat.mul_le_mul_left _ (by omega)
  have first := Nat.le_mul_of_pos_right (n ^ C) (by omega : 0 < S)
  have second := Nat.le_self_pow (n := C + 1) C.succ_ne_zero S
  refine (concrete J t r (S ^ (C + 2)) range (by omega) bounded fun w long short => ?_).mono (by omega) ?_
  · obtain ⟨many, few⟩ := tables w long short
    obtain ⟨t', le, hard⟩ := hard ⟨_, many⟩ w rfl
    exact ⟨t', le.trans (heavy _ few), by rwa [Nat.cast_pow]⟩
  · rw [div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (by omega)), one_mul]
    exact_mod_cast (by omega : n ^ C * S ≤ S ^ (C + 2))

end PlantedXor
