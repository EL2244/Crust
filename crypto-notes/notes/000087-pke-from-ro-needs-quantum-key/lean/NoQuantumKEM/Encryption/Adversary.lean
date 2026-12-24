import NoQuantumKEM.Statements
import NoQuantumKEM.Background.Algorithms
import NoQuantumKEM.Attack

/-!
# From the eavesdropper to an adversary against encryption

Encrypting a uniform bit is a KEM, and an eavesdropper on it guesses the plaintext.
-/

namespace NoQuantumKEM
open Matrix Finset Shared.Quantum
open scoped Kronecker

variable {X Y : Register} [AddCommGroup Y]

/-- One algorithm draws a uniform bit, and outputs it together with its encryption. -/
theorem Encryption.exists_encapsulation (E : Encryption (X × Y)) {s : ℕ} (size : E.SizeAtMost s) (pk : E.PublicKey) :
    ∃ enc : QueryChannel (X × Y) Unit (Bool × E.Ciphertext), enc.queries ≤ s ∧
      ∀ H m, stateWith enc (standardOracle H) m = (unif Bool).mass m • (E.enc pk m).run (standardOracle H) 1 := by
  obtain ⟨enc, queries, run⟩ := Costs.mix (unif Bool) fun m =>
    ((costs_run (E.enc pk m)).mono (size.enc pk m)).andThen (StateCosts.const (isState_ket m).isDensity).prepend
  refine ⟨enc, queries, fun H m => ?_⟩
  simp only [stateWith, run, averageState_eq_sum]
  ext c c'
  cases m <;> simp [branch_apply, ketbra_apply, ket_apply]

omit [AddCommGroup Y] in
/-- A scheme of size `s` meets one of the two hypotheses on the keys, with `S = s²`. -/
theorem Encryption.SizeAtMost.keys {E : Encryption (X × Y)} {s S : ℕ} (size : E.SizeAtMost s) (large : s * s ≤ S) :
    (Fintype.card E.PublicKey ≤ 2 ^ S ∧ Fintype.card E.SecretKey ≤ 2 ^ S) ∨
      E.gen.queries * Real.logb 2 (Fintype.card Y * Fintype.card X) ≤ S := by
  have longer : 2 ^ s ≤ 2 ^ S := Nat.pow_le_pow_right two_pos ((Nat.le_mul_self s).trans large)
  refine size.lengths.imp (fun short => ⟨short.1.trans longer, short.2.trans longer⟩) fun short => ?_
  have bits : Real.logb 2 (Fintype.card Y * Fintype.card X) ≤ s := by
    rw [Real.logb_le_iff_le_rpow one_lt_two
      (mul_pos (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 Fintype.card_pos)), Real.rpow_natCast]
    rw [Fintype.card_prod, mul_comm] at short
    exact_mod_cast short
  exact (mul_le_mul_of_nonneg_left bits (Nat.cast_nonneg _)).trans
    (by exact_mod_cast (Nat.mul_le_mul_right s size.gen).trans large)

/-- The bound of Theorem 1.1 is a polynomial in `t`, if `n = 2 t`, `S = t²` and `1 / δ ≤ t`. -/
theorem exists_polynomial_bound (C : ℝ) (a b c : ℕ) : ∃ C' : ℕ, ∀ t P : ℕ, 0 < P → P ≤ t →
    C * (2 * t : ℕ) ^ a * ((t * t : ℕ) + Real.logb 2 (1 / (1 / P))) ^ b / (1 / P) ^ c ≤ (C' * t ^ C' : ℕ) := by
  refine ⟨⌈|C| * 2 ^ (a + b)⌉₊ + (a + 2 * b + c), fun t P pos le => ?_⟩
  have one_le_P : (1 : ℝ) ≤ P := Nat.one_le_cast.2 pos
  have P_le : (P : ℝ) ≤ t := Nat.cast_le.2 le
  have one_le_t := one_le_P.trans P_le
  have := Real.logb_nonneg one_lt_two one_le_P
  have : Real.logb 2 P ≤ t * t := by
    rw [Real.logb_le_iff_le_rpow one_lt_two (by positivity), ← Nat.cast_mul, Real.rpow_natCast]
    exact_mod_cast (le.trans (Nat.le_mul_self t)).trans Nat.lt_two_pow_self.le
  have := le_abs_self C
  rw [one_div_one_div, one_div, inv_pow, div_inv_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  calc _ ≤ |C| * ((2 : ℕ) * t) ^ a * (t * t + t * t) ^ b * t ^ c := by gcongr
    _ = |C| * 2 ^ (a + b) * t ^ (a + 2 * b + c) := by push_cast; ring
    _ ≤ _ := mul_le_mul ((Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_add_right _ _)))
        (pow_le_pow_right₀ one_le_t (Nat.le_add_left _ _)) (by positivity) (Nat.cast_nonneg _)

/-- With polynomially many queries, an adversary guesses the plaintext nearly as often as it is decrypted. -/
theorem exists_adversary : ∃ C : ℕ, ∀ (X Y : Register) [AddCommGroup Y] (E : Encryption (X × Y)) (s P : ℕ),
    E.SizeAtMost s → 0 < P →
    ∃ A : (X → Y) → Op E.Challenge → Op Bool, Costs A (C * (s + P) ^ C) ∧
      (unif (X → Y)).ex (fun H => E.correctness (standardOracle H)) - 1 / P ≤
        (unif (X → Y)).ex fun H => E.guessProb (standardOracle H) (A H) := by
  obtain ⟨C, attack⟩ := main_theorem
  obtain ⟨C', polynomial⟩ := exists_polynomial_bound C 480 84 406
  refine ⟨C', fun X Y _ E s P size pos => ?_⟩
  have P_pos : (0 : ℝ) < P := Nat.cast_pos.2 pos
  choose enc enc_queries encrypts using E.exists_encapsulation size
  let M : KEM X Y := ⟨E.PublicKey, E.SecretKey, ⟨Bool⟩, E.Ciphertext, E.gen, enc, E.dec⟩
  have hasSize : M.HasSize ((s + P) * (s + P)) (2 * (s + P)) :=
    ⟨fun pk => (add_le_add (enc_queries pk) (size.dec pk)).trans (by omega),
      size.keys (Nat.mul_le_mul (Nat.le_add_right s P) (Nat.le_add_right s P))⟩
  obtain ⟨eve, few, success⟩ : ∃ eve : E.PublicKey → QueryChannel (X × Y) E.Ciphertext Bool, _ :=
    attack X Y M _ _ (1 / P) (Nat.mul_pos (by omega) (by omega)) (by omega) hasSize (by positivity)
      ((div_le_one P_pos).2 (Nat.one_le_cast.2 pos))
  refine ⟨fun H ρ => ∑ pk, (eve pk).run (standardOracle H) (branch ρ pk), Costs.cases fun pk =>
    (costs_run (eve pk)).mono (Nat.cast_le.1 ((few pk).trans (polynomial _ P pos (Nat.le_add_left P s)))), ?_⟩
  have completeness : M.completeness = (unif (X → Y)).ex fun H => E.correctness (standardOracle H) := by
    refine Law.ex_congr _ fun H => ?_
    show ∑ pk, ∑ m, (E.dec pk).prob _ (stateWith E.gen _ pk ⊗ₖ stateWith (enc pk) _ m) (· = m) = _
    simp only [encrypts, kronecker_smul, prob_smul, Encryption.correctness, Law.ex_eq_sum_mass, mul_sum]
    exact sum_comm
  refine (completeness ▸ success).trans_eq (Law.ex_congr _ fun H => ?_)
  show ∑ pk, probOf E.gen _ pk * ∑ m, (eve pk).prob _ (stateWith (enc pk) _ m) (· = m) = _
  calc _ = (unif Bool).ex fun m => ∑ pk, (eve pk).prob (standardOracle H)
          (probOf E.gen (standardOracle H) pk • (E.enc pk m).run (standardOracle H) 1) (· = m) := by
        simp only [encrypts, prob_smul, Law.ex_sum, Law.ex_const_mul, ← Law.ex_eq_sum_mass]
    _ = _ := by
        simp only [Encryption.guessProb, Encryption.challenge, branch_controlled, expectation_sum_right,
          QueryChannel.prob]

end NoQuantumKEM
