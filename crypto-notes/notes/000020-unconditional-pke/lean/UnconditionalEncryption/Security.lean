import UnconditionalEncryption.Statements.Construction
import UnconditionalEncryption.KeyLength
import UnconditionalEncryption.LowerBound
import UnconditionalEncryption.ToParity
import UnconditionalEncryption.Security.Boolean
import UnconditionalEncryption.Security.Quantum
import UnconditionalEncryption.Security.HardLength
import Shared.LinearAlgebra.GrowthTactic

/-!
# The scheme is secure (Section 14.3)

The reduction runs the adversary once, adds `2n` gates, and loses only correlation (Figure 6):

    which message was encrypted  ⟹  a parity of many key bits  ⟹  a parity of a constant fraction of the cells
                                 ⟹  the inner product of one array with a permutation of another

For one of the word lengths, the lower bound says that no small circuit can guess the last of these.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Filter
open Superlinear (Lists NoPredictor meanCorrelation)
set_option synthInstance.maxSize 2048

variable {ℓ c₀ n p t : ℕ} {D : Design ℓ} {S : Scheme ℓ} {j : Fin D.lengths}

/-- **Lemma 14.6.** An adversary with advantage `2⁻ˡ` is a permutation predictor with mean correlation above `2^(-3kN)`, once
her public key is made from the predictor's input, and her ciphertext from her own messages, with one gate for each bit. -/
theorem adversary_to_predictor (std : D.IsStandard c₀ n p) (pos : 0 < ℓ) (I : Implementation D S)
    (shape : (D.layout j).HasShape D.protocol.N (extraAddressBits c₀) t)
    (words : 3 * (D.k * D.protocol.N) ≤ t * 2 ^ (D.layout j).w) (A : Strategy S) (breaks : 1 / 2 ^ ℓ ≤ A.advantage) :
    ∃ (labels : Lists t (D.layout j).w (2 * (D.layout j).w)) (key : PredictorInput t (D.layout j).w → Str S.pkLength)
      (challenge : (F2 → Str ℓ) → Str S.ctLength), HasCirc key S.pkLength ∧ ReadsOneBit challenge ∧
      1 / 2 ^ (3 * (D.k * D.protocol.N)) < meanCorrelation labels fun z => (A.answer (key z) challenge).ex bitSign := by
  -- The adversary is correlated with a parity `ξ` of the cells.
  obtain ⟨β, r, o, y, z, ξ, degree, correlated⟩ := adversary_to_parity pos std.protocol std.resilient (A.behavior I) <| by
    rw [A.correlation_behavior, ← mul_one_div]
    linarith
  have heavy : 4 * (D.k * D.protocol.N) ≤ 2 ^ extraAddressBits c₀ * hammingNorm ξ :=
    calc 4 * (D.k * D.protocol.N) ≤ 4 * (c₀ * ℓ * D.protocol.N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ std.k_le)
      _ = 4 * c₀ * (ℓ * D.protocol.N) := by ring
      _ ≤ 4 * c₀ * (256 * hammingNorm ξ) := Nat.mul_le_mul_left _ degree
      _ = 1024 * c₀ * hammingNorm ξ := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (le_two_pow_extraAddressBits c₀)
  have loss : (1 / 2 ^ (3 * (D.k * D.protocol.N)) + 1 / 2 ^ (t * 2 ^ (D.layout j).w) : ℝ) < 1 / 2 ^ (2 * (D.k * D.protocol.N)) := by
    have cells : 3 * ℓ ≤ D.k * D.protocol.N := (std.le_k pos).trans (Nat.le_mul_of_pos_right _ std.N_pos)
    calc _ < (1 / 2 ^ (2 * (D.k * D.protocol.N) + 1) + 1 / 2 ^ (2 * (D.k * D.protocol.N) + 1) : ℝ) := by
          apply add_lt_add <;> exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ one_lt_two (by omega))
      _ = _ := by rw [pow_succ, ← div_div, add_halves]
  -- That parity contains the inner product of one array with a permutation of another.
  obtain ⟨labels, φ, circuit, predicts⟩ := D.parity_to_permutation ξ j shape heavy
    (e := fun x => (A.behavior I).guess β r (x, o, y) z) (fun _ => Behavior.abs_guess_le ..) (by positivity)
    (loss.trans_le correlated)
  simp only [A.guess_behavior] at predicts
  exact ⟨labels, _, _, I.hasCirc_key circuit o y, I.readsOneBit pos z r β, predicts⟩

/-- **The reduction.** If one of the word lengths has no predictor of `T + 2n` gates, then the scheme is secure against `T`
gates. Boolean adversaries give Boolean predictors, and quantum adversaries give quantum predictors. -/
theorem secure_of_noPredictor (std : D.IsStandard c₀ n p) (pos : 0 < ℓ) (I : Implementation D S) (short : D.bits ≤ n)
    (shape : (D.layout j).HasShape D.protocol.N (extraAddressBits c₀) t)
    (words : 3 * (D.k * D.protocol.N) ≤ t * 2 ^ (D.layout j).w) {arity κ : ℕ} {T ε : ℝ}
    (hard : NoPredictor (max arity 3) t (D.layout j).w κ ε) (weak : ε ≤ 1 / 2 ^ (3 * (D.k * D.protocol.N)))
    (fits : ∀ s : ℕ, s ≤ T → s + 2 * n ≤ κ * (t * (D.layout j).w * 2 ^ (D.layout j).w)) :
    S.Secure T (1 / 2 ^ ℓ) ∧ S.QuantumSecure arity T (1 / 2 ^ ℓ) := by
  have lengths : S.pkLength + ℓ + S.ctLength ≤ n := I.lengths_le.trans short
  constructor
  · refine fun A size => le_of_not_ge fun breaks => ?_
    obtain ⟨labels, key, challenge, cheap, simple, predicts⟩ :=
      adversary_to_predictor std pos I shape words A.strategy (breaks.trans A.advantage_strategy.ge)
    obtain ⟨guess, circuit, answer_eq⟩ := A.exists_circuit cheap simple
    simp only [answer_eq, Law.ex_pure] at predicts
    exact lt_asymm (weak.trans_lt predicts) (hard.boolean labels guess (circuit.mono (le_trans (by omega) (fits _ size))))
  · refine fun A size => le_of_not_ge fun breaks => ?_
    obtain ⟨labels, key, challenge, cheap, simple, predicts⟩ :=
      adversary_to_predictor std pos I shape words A.strategy (breaks.trans A.advantage_strategy.ge)
    have circuit := (A.hasQuantumCirc_answer simple).comp (le_max_right _ _) cheap
    rw [len_fun, len_F2, Fintype.card_fin] at circuit
    exact lt_asymm (weak.trans_lt predicts) (hard.quantum labels _ (circuit.mono (le_trans (by omega) (fits _ size))))

/-- The ratio `n / ℓ` is below `p⁸⁰⁰`, so a small enough power of it is below `p ^ δ`. -/
theorem Regime.ratio_rpow_le (regime : Regime n ℓ p) (large : 2 ≤ p) {δ : ℝ} (pos : 0 < δ) :
    (n / ℓ : ℝ) ^ (δ / 800) ≤ (p : ℝ) ^ δ := by
  have ratio_le : (n / ℓ : ℝ) ≤ (p : ℝ) ^ (2 * 400) := by
    rw [div_le_iff₀ (Nat.cast_pos.2 regime.pos), ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, pow_mul]
    refine regime.lt.le.trans (Nat.mul_le_mul_right _ ?_)
    generalize 400 = e
    exact Nat.pow_le_pow_left (by nlinarith) e
  refine (Real.rpow_le_rpow (by positivity) ratio_le (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast_mul p.cast_nonneg]
  exact congrArg _ (by push_cast; ring)

theorem eventually_log_sq_le (C : ℕ) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ p : ℕ in atTop, ((C * (Nat.clog 2 p + 1) ^ 2 : ℕ) : ℝ) ≤ (p : ℝ) ^ δ := by
  growth

/-- **The security part of Theorem 10.4.** -/
theorem construction_is_secure : ConstructionIsSecure := by
  obtain ⟨δ, δ_pos, lowerBound⟩ := permuting_is_expensive 3
  refine ⟨δ / 800, by positivity, fun S ⟨c₀, standard⟩ arity => ?_⟩
  refine (standard.and (.of_eventually (Q := fun n ℓ p => ∀ D : Design ℓ, D.IsStandard c₀ n p → Implementation D (S n ℓ) →
    (S n ℓ).Secure ((n / ℓ) ^ (δ / 800) * n) (1 / 2 ^ ℓ) ∧ (S n ℓ).QuantumSecure arity ((n / ℓ) ^ (δ / 800) * n) (1 / 2 ^ ℓ))
    ?_)).mono fun n ℓ ⟨⟨D, std, ⟨I⟩⟩, secure⟩ => secure D std I
  filter_upwards [lowerBound (max arity 3), Design.eventually_estimates c₀, eventually_bits_le c₀, eventually_ge_atTop 2,
    eventually_log_sq_le (400 * (2 ^ extraAddressBits c₀) ^ 2) δ_pos]
  -- The lower bound gives a hard word length `w ≤ p`, and the scheme has a layout for it.
  rintro p ⟨d, w, d_power, w_power, le_d, d_le, w_le, hard⟩ est bits two_le large n ℓ regime D std I
  have short : D.bits ≤ n := (Nat.le_mul_of_pos_left _ two_pos).trans (bits n ℓ regime D std)
  obtain ⟨j, t, rfl, t_power, shape, words, gates⟩ :=
    std.exists_hard_layout regime (est n ℓ regime D std) w_power (Nat.cast_le.1 (large.trans le_d)) d_le w_le
  have d_pos : 0 < d := Nat.pos_of_isPowerOfTwo d_power
  refine secure_of_noPredictor std regime.pos I short shape ((Nat.le_mul_of_pos_right _ d_pos).trans words) (hard t t_power)
    ?correlation ?gates
  case correlation =>
    have exponent : ((3 * (D.k * D.protocol.N) : ℕ) : ℝ) ≤ t * 2 ^ (D.layout j).w / d :=
      (le_div_iff₀ (Nat.cast_pos.2 d_pos)).2 (by exact_mod_cast words)
    rw [one_div, ← Real.rpow_natCast 2 (3 * _), ← Real.rpow_neg zero_le_two]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg exponent)
  case gates =>
    intro s size
    have gap : (n / ℓ : ℝ) ^ (δ / 800) ≤ d := (regime.ratio_rpow_le two_le δ_pos).trans le_d
    have : s ≤ d * n := by exact_mod_cast size.trans (mul_le_mul_of_nonneg_right gap n.cast_nonneg)
    omega

end UnconditionalEncryption
