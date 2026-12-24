import ShannonKEM.GeneralForm.Bounds
import ShannonKEM.Background.CloseRates
import ShannonKEM.Background.KeepTactic
/-!
# The advantage for each step

The theorem bounds the advantage by the attacker's cost times `advantagePerStep`. That number has a
term for decoding a key, one for decoding a ciphertext, one for guessing a message, one for finding a
failure and one for guessing a key seed. This file chooses the losses of the reduction from the
weights `p`, and shows that the terms which the reduction gives fit under these five
(`terms_le_advantagePerStep`).
-/
noncomputable section
namespace ShannonKEM.Scheme
open Classical
set_option exponentiation.threshold 1000
variable {R : Parameters} {C : Constants} {p : Weights} {Wa Wb U V N h : ℕ}

/-! ## Small inequalities -/

theorem cast_cube_le (l : N ≤ 2 ^ 64) : (N * (N * N) : ℚ) ≤ 2 ^ 192 := by
  exact_mod_cast Nat.mul_le_mul l (Nat.mul_le_mul l l)

/-- A bound of 1 or more on the difference of two probabilities holds trivially. -/
theorem abs_sub_le_of_one_le {g g' z : ℚ} (hg : 0 ≤ g ∧ g ≤ 1) (hg' : 0 ≤ g' ∧ g' ≤ 1) (hz : 1 ≤ z) :
    |g - g'| ≤ z :=
  abs_le'.2 ⟨by linarith, by linarith⟩

/-- If the assumed cost grows in proportion to the greatest number of instances, then the number of
instances divided by that cost does not grow. -/
theorem count_div_cost_le {u v W : ℕ} (few : V ≤ u) (hu : 0 < u) (hv : 0 < v) :
    V * ((u * W : ℕ) : ℚ)⁻¹ ≤ v * ((v * W : ℕ) : ℚ)⁻¹ := by
  have cancel {u : ℕ} (hu : 0 < u) : u * ((u * W : ℕ) : ℚ)⁻¹ = (W : ℚ)⁻¹ := by
    rw [Nat.cast_mul, mul_inv, mul_inv_cancel_left₀ (by positivity)]
  rw [cancel hv, ← cancel hu]
  gcongr

/-! ## Bounds on the advantage for each step -/

theorem worstFailure_pos : 0 < C.worstFailure U := by unfold Constants.worstFailure; positivity

/-- The worst of more keys is worse. -/
theorem worstFailure_le_worstFailure {u : ℕ} (ordered : C.f'' ≤ C.f' ∧ C.f' ≤ C.f) (more : U ≤ u) :
    C.worstFailure U ≤ C.worstFailure u :=
  one_div_pow_le_one_div_pow_of_le one_le_two (by split_ifs <;> omega)

/-- The advantage for each step is greatest for the most keys and ciphertexts, the lowest assumed costs
for each of them, and the cheapest hash queries. -/
theorem advantagePerStep_le_of_le {u v n h0 wa wb : ℕ}
    (perKey : V * (Wa : ℚ)⁻¹ ≤ v * (wa : ℚ)⁻¹) (perCiphertext : N * (Wb : ℚ)⁻¹ ≤ n * (wb : ℚ)⁻¹)
    (ordered : C.f'' ≤ C.f' ∧ C.f' ≤ C.f) (fewer : U ≤ u ∧ V ≤ v ∧ N ≤ n)
    (positive : 0 < h0) (dearer : h0 ≤ h) :
    R.advantagePerStep C p Wa Wb U V N h ≤ R.advantagePerStep C p wa wb u v n h0 := by
  obtain ⟨hx, hy, hz, -, hσ⟩ := p.ok
  obtain ⟨keys, recipients, targets⟩ := fewer
  have key : (V * C.ΦA / Wa / p.x : ℚ) ≤ v * C.ΦA / wa / p.x := by
    linear_combination (C.ΦA / p.x) * perKey
  have ciphertext : (N * C.ΦB / Wb / p.y : ℚ) ≤ n * C.ΦB / wb / p.y := by
    linear_combination (C.ΦB / p.y) * perCiphertext
  have worse := worstFailure_le_worstFailure ordered keys
  have failure : 0 < C.worstFailure u := worstFailure_pos
  simp only [Parameters.advantagePerStep, ← div_div]
  refine add_le_add (add_le_add (add_le_add (add_le_add key ciphertext) ?_) ?_) ?_ <;> gcongr

/-- It exceeds its terms for decoding a ciphertext and for guessing a key seed. -/
theorem lt_advantagePerStep (chain : 0 < R.chainLength) (query : 0 < h) :
    N * C.ΦB * (Wb : ℚ)⁻¹ + V / 2 ^ 316 < R.advantagePerStep C p Wa Wb U V N h := by
  obtain ⟨hx, hy, hz, total, hσ⟩ := p.ok
  have failure : 0 < C.worstFailure U := worstFailure_pos
  refine add_lt_add_of_lt_of_le (lt_add_of_le_of_pos ?_ (by positivity)) le_rfl
  refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) ?_) (by positivity)
  rw [← div_eq_mul_inv]
  exact le_div_self (by positivity) hy (by linarith)

/-- If the term for decoding a ciphertext is above 1 at the cost `X`, the theorem claims nothing. -/
theorem one_le_mul_advantagePerStep {Φb : ℕ} {X : ℚ} (loss : 10101 / 10000 * Φb ≤ (C.ΦB : ℚ)) (cost : 0 ≤ X)
    (chain : 0 < R.chainLength) (query : 0 < h) (large : ¬ X * (N * Φb * (Wb : ℚ)⁻¹) ≤ 1) :
    1 + 1 / 2 ^ 20 ≤ X * R.advantagePerStep C p Wa Wb U V N h :=
  calc _ ≤ 10101 / 10000 * (X * (N * Φb * (Wb : ℚ)⁻¹)) := by linarith [not_le.1 large]
    _ = X * (N * (10101 / 10000 * Φb) * (Wb : ℚ)⁻¹ + 0) := by ring
    _ ≤ X * (N * C.ΦB * (Wb : ℚ)⁻¹ + V / 2 ^ 316) := by gcongr; positivity
    _ ≤ _ := mul_le_mul_of_nonneg_left (lt_advantagePerStep chain query).le cost

/-! ## The losses for given weights

The factor 101/100 pays for the rejection of keys by the overlap test, and 1 + 2^-100 for the bias of
the sender's sampler. -/

/-- The loss for decoding a key, if the solver's loss is `Φ`. -/
def Weights.lossForKey (p : Weights) (Φ : ℕ) : ℚ := 101 / 100 * (p.x⁻¹ * Φ)

/-- The loss for decoding a ciphertext. -/
def Weights.lossForCiphertext (p : Weights) (Φ : ℕ) : ℚ := 101 / 100 * ((1 + 1 / 2 ^ 100) * (p.y⁻¹ * Φ))

/-- The factor on the probability of guessing a message. -/
def Weights.factorForGuess (p : Weights) : ℚ := 101 / 100 * ((1 + 1 / 2 ^ 100) * p.z⁻¹)

/-- The further loss for a ciphertext, in proportion to the fraction of all messages that the attacker
has time to guess. -/
def Weights.lossForGuess (p : Weights) (Φ : ℕ) : ℚ := p.factorForGuess * ((1 + 1 / 2 ^ 100) * (1 + p.σ)) * Φ

/-- What each ciphertext adds to the worth of one guess. -/
def Weights.excessForGuess (p : Weights) : ℚ := (1 + 1 / 2 ^ 100) * (1 + p.σ⁻¹) - 1

/-- The reduction uses (√a + √b)² ≤ (1 + k) a + (1 + 1/k) b three times, with the ratios `k`, `ν` and
`κ`. These can be chosen so that it has the losses above. -/
theorem Weights.exists_ratios (p : Weights) (Φa Φb : ℕ) : ∃ k ν κ : ℚ,
    ((0 : ℚ) ≤ 101 / 100 ∧ (1 : ℚ) ≤ 1 + 1 / 2 ^ 100 ∧ 0 < k ∧ 0 < ν ∧ 0 < κ) ∧
    101 / 100 * ((1 + k⁻¹) * Φa) ≤ p.lossForKey Φa ∧
    101 / 100 * ((1 + k) * ((1 + 1 / 2 ^ 100) * ((1 + ν⁻¹) * Φb))) ≤ p.lossForCiphertext Φb ∧
    101 / 100 * ((1 + k) * ((1 + 1 / 2 ^ 100) * ((1 + ν) * ((1 + 1 / 2 ^ 100) * (1 + κ⁻¹)) * Φb))) ≤
      p.lossForGuess Φb ∧
    101 / 100 * ((1 + k) * ((1 + 1 / 2 ^ 100) * (1 + ν))) ≤ p.factorForGuess ∧
    (1 + 1 / 2 ^ 100) * (1 + κ) - 1 ≤ p.excessForGuess := by
  obtain ⟨hx, hy, hz, total, hσ⟩ := p.ok
  have key : 1 + (p.x / (p.y + p.z))⁻¹ = p.x⁻¹ := by field_simp; linarith
  have rest : 1 + p.x / (p.y + p.z) = (p.y + p.z)⁻¹ := by field_simp; linarith
  refine ⟨p.x / (p.y + p.z), p.y / p.z, p.σ⁻¹,
    ⟨by norm_num, by norm_num, by positivity, by positivity, by positivity⟩, ?_⟩
  rw [key, rest, inv_inv, Weights.lossForCiphertext, Weights.lossForGuess, Weights.factorForGuess]
  refine ⟨le_rfl, le_of_eq ?_, le_of_eq ?_, le_of_eq ?_, le_rfl⟩ <;> field

theorem Weights.losses_nonneg (p : Weights) (Φa Φb : ℕ) :
    0 ≤ p.lossForKey Φa ∧ 0 ≤ p.lossForCiphertext Φb ∧ 0 ≤ p.lossForGuess Φb ∧ 0 ≤ p.factorForGuess ∧ 0 ≤ p.excessForGuess := by
  obtain ⟨hx, hy, hz, -, hσ⟩ := p.ok
  unfold Weights.lossForKey Weights.lossForCiphertext Weights.lossForGuess Weights.factorForGuess Weights.excessForGuess
  exact ⟨by positivity, by positivity, by positivity, by positivity, by linarith [inv_pos.2 hσ]⟩

/-! ## Adding up -/

/-- All the terms that grow with the fraction of the messages that are guessed. The two quarters are
for guessing a tag and a pre-key, and `y` is the term for decoding a ciphertext. -/
theorem guessing_terms_le {y : ℚ} (small : y ≤ 1) (few : N ≤ 2 ^ 64) :
    (1 + 1 / 2 ^ 20) * (16385 / 16384 * (p.factorForGuess * ((1 + 1 / 2 ^ 100) * (1 + p.σ) * y +
        V * (1 + N * (N * N) / 2 ^ 256) + N * p.excessForGuess) + 1 / 4) + 1 / 4) ≤
      102 / 100 * (V + N * p.σ⁻¹ + p.σ + 2) * p.z⁻¹ := by
  obtain ⟨hx, hy, hz, total, hσ⟩ := p.ok
  have worth : (1 + 1 / 2 ^ 100) * (1 + p.σ) * y + V * (1 + N * (N * N) / 2 ^ 256) + N * p.excessForGuess ≤
      1001 / 1000 * (V + N * p.σ⁻¹ + p.σ + 1) := by
    have hN : (N : ℚ) ≤ 2 ^ 64 := mod_cast few
    have hV : (0 : ℚ) ≤ V := V.cast_nonneg
    have : 0 ≤ N * p.σ⁻¹ := by positivity
    rw [Weights.excessForGuess]
    linarith [mul_le_mul_of_nonneg_left (cast_cube_le few) hV, mul_le_mul_of_nonneg_left small hσ.le]
  have weight : 1 ≤ p.z⁻¹ := (one_le_inv₀ hz).2 (by linarith)
  have : 0 ≤ p.z⁻¹ * (V + N * p.σ⁻¹ + p.σ + 1) := by positivity
  rw [Weights.factorForGuess]
  linarith [mul_le_mul_of_nonneg_left worth (inv_pos.2 hz).le]

/-- The terms of the reduction, for an attacker of cost `X` with `n` hash queries, add up to at most
`X` times the advantage for each step. A factor 1 + 2^-20 is left to spare. -/
theorem terms_le_advantagePerStep {Φa Φb : ℕ} {X n : ℚ}
    (numbers : 10101 / 10000 * Φa ≤ (C.ΦA : ℚ) ∧ 10101 / 10000 * Φb ≤ (C.ΦB : ℚ) ∧
      (1 / 2 ^ 316 : ℚ) ≤ (R.chainLength : ℚ)⁻¹ * (2 ^ R.lm)⁻¹ ∧
      (2 ^ R.lm / 2 ^ 559 : ℚ) * 4 ≤ (2 ^ R.lm)⁻¹)
    (hX : 0 ≤ X) (hn : 0 ≤ n) (queries : n ≤ X * (h : ℚ)⁻¹) (few : N ≤ 2 ^ 64)
    (small : X * (N * Φb * (Wb : ℚ)⁻¹) ≤ 1) :
    (1 + 1 / 2 ^ 20) *
        -- decoding a key or a ciphertext
        (X * (V * p.lossForKey Φa / Wa +
          N * (p.lossForCiphertext Φb + p.lossForGuess Φb * (n * (16385 / 16384 * (R.chainLength : ℚ)⁻¹) / 2 ^ R.lm)) / Wb) +
        -- a failure, and guessing a tag, a message or a pre-key
        n * (16385 / 16384 * (R.chainLength : ℚ)⁻¹ *
          (257 / 256 * C.worstFailure U + 2 ^ R.lm / 2 ^ 559 +
            p.factorForGuess * (V * (1 + N * (N * N) / 2 ^ 256) + N * p.excessForGuess) / 2 ^ R.lm) + 1 / 2 ^ 318)) +
      X * V / 2 ^ 316 ≤ X * R.advantagePerStep C p Wa Wb U V N h := by
  obtain ⟨hx, hy, hz, -, hσ⟩ := p.ok
  obtain ⟨lossA, lossB, preKeys, tags⟩ := numbers
  have : 0 < C.worstFailure U := worstFailure_pos
  -- The rounded constants cover the exact ones.
  have key : (1 + 1 / 2 ^ 20) * (101 / 100) * Φa ≤ (C.ΦA : ℚ) := by
    linarith [Φa.cast_nonneg (α := ℚ)]
  have ciphertext : (1 + 1 / 2 ^ 20) * (101 / 100) * (1 + 1 / 2 ^ 100) * Φb ≤ (C.ΦB : ℚ) := by
    linarith [Φb.cast_nonneg (α := ℚ)]
  have failure : (1 + 1 / 2 ^ 20) * (16385 / 16384) * (257 / 256) ≤ (1004 / 1000 : ℚ) := by norm_num
  have guessing := guessing_terms_le (p := p) (V := V) small few
  unfold Parameters.advantagePerStep Weights.lossForKey Weights.lossForCiphertext Weights.lossForGuess
  linear_combination (X * V / Wa / p.x) * key + (X * N / Wb / p.y) * ciphertext +
    (n * C.worstFailure U / R.chainLength) * failure +
    (n / R.chainLength / 2 ^ R.lm) * guessing +
    ((1 + 1 / 2 ^ 20) * n / 4) * (preKeys + (16385 / 16384 / R.chainLength) * tags) +
    ((102 / 100 * (V + N / p.σ + p.σ + 2) / 2 ^ R.lm / p.z + 1004 / 1000 * C.worstFailure U) /
      R.chainLength) * queries

end ShannonKEM.Scheme
