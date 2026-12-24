import CircuitMinimization.Learning.Basic
import CircuitMinimization.Learning.Boosting
import CircuitMinimization.Learning.Distinguisher
import Shared.LinearAlgebra.GrowthTactic
import Shared.Probability.Part

/-! # The assumptions make learning hard

The proof uses its assumptions only through this file. A learner of size 2^(n/q), for a large constant q, would solve Gap-MCSP by
boosting, break every weak pseudorandom function, and give a natural property. -/

namespace CircuitMinimization
open Complexity Cryptography Filter

/-- The assumption H n s, on circuits with n inputs and s ≤ n² gates, implies that learning them takes size exponential in n. -/
def RulesOutLearning (H : ℕ → ℝ → Prop) : Prop :=
  ∃ q, 0 < q ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, ⌊s⌋₊ ≤ n ^ 2 → H n s → ¬Learnable n ⌊s⌋₊ (2 ^ (n / q))

theorem eventually_square_le {q : ℕ} (pos : 0 < q) : ∀ᶠ n : ℕ in atTop, 256 ≤ 2 ^ (n / q) ∧ n ≤ 2 ^ (n / q) ∧ n ^ 2 ≤ 2 ^ (n / q) :=
  (by growth : ∀ᶠ n : ℕ in atTop, 256 + n + n ^ 2 ≤ 2 ^ (n / q)).mono fun n h => by omega

/-- For a large q, any fixed power of 2^(n/q) is at most N^δ. -/
theorem exists_root_le {δ : ℝ} (pos : 0 < δ) (k : ℕ) : ∃ q, 0 < q ∧ ∀ n : ℕ, (((2 ^ (n / q)) ^ k : ℕ) : ℝ) ≤ (2 ^ n : ℝ) ^ δ := by
  obtain ⟨q, large⟩ := exists_nat_gt (k / δ)
  refine ⟨q, Nat.cast_pos.1 (lt_of_le_of_lt (by positivity) large), fun n => ?_⟩
  have floor : ((n / q : ℕ) : ℝ) * q ≤ n := by exact_mod_cast Nat.div_mul_le_self n q
  have := mul_le_mul_of_nonneg_left ((div_lt_iff₀ pos).1 large).le (Nat.cast_nonneg (n / q))
  rw [← pow_mul, Nat.cast_pow, ← Real.rpow_natCast_mul zero_le_two, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [mul_le_mul_of_nonneg_right floor pos.le])

/-- The hardness of learning itself, with the exponent rounded. -/
theorem hardness_rules_out_learning {δ : ℝ} (pos : 0 < δ) : RulesOutLearning fun n s => LearningIsHard n s δ := by
  obtain ⟨q, q_pos, root⟩ := exists_root_le pos 1
  refine ⟨q, q_pos, .of_forall fun n s _ hard easy => hard (easy.mono le_rfl (Nat.le_floor ?_))⟩
  rw [mul_comm, Real.rpow_natCast_mul zero_le_two]
  simpa only [pow_one] using root n

/-- Boosting on the whole truth table would solve Gap-MCSP. -/
theorem MinimizationIsHard.not_learnable {n y : ℕ} {s δ : ℝ} (hard : MinimizationIsHard n s δ) (large : 256 ≤ y) (hn : n ≤ y)
    (hs : ⌊s⌋₊ ≤ y) (root : ((y ^ 18 : ℕ) : ℝ) ≤ (2 ^ n : ℝ) ^ δ) : ¬Learnable n ⌊s⌋₊ y := fun learnable => hard <| by
  have length : Fintype.card (Str n) = 2 ^ n := by simp
  obtain ⟨test, circuit, accepts, only⟩ := learnable.boost (fun x => x) length.le large hn hs
  refine ⟨test, circuit.mono (Nat.le_floor ?_), fun f => ⟨accepts f, fun big => F2.ne_one_iff.1 fun accepted => big ?_⟩⟩
  · rw [Real.rpow_add (by positivity), Real.rpow_one, Nat.cast_mul, length, mul_comm, Nat.cast_pow 2 n, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left root (by positivity)
  · obtain ⟨g, small, rfl⟩ := only f accepted
    exact small.mono (Nat.le_floor root)

theorem minimization_rules_out_learning {δ : ℝ} (pos : 0 < δ) : RulesOutLearning fun n s => MinimizationIsHard n s δ := by
  obtain ⟨q, q_pos, root⟩ := exists_root_le pos 18
  exact ⟨q, q_pos, (eventually_square_le q_pos).mono fun n ⟨large, hn, square⟩ s hs hard =>
    hard.not_learnable large hn (hs.trans square) (root n)⟩

/-- The learner's prediction would be right more often for a weak pseudorandom function than for random bits. -/
theorem weak_prf_rules_out_learning {δ : ℝ} (pos : 0 < δ) : RulesOutLearning fun n s => WeakPrfExists n s δ := by
  obtain ⟨q, q_pos, root⟩ := exists_root_le pos 2
  refine ⟨q, q_pos, (eventually_square_le q_pos).mono fun n ⟨large, _⟩ s _ ⟨F, D, small, ε, lt, secure⟩ learnable =>
    lt.not_ge (learnable.distinguish ?_ small secure)⟩
  rw [mul_comm, Real.rpow_natCast_mul zero_le_two]
  exact (lt_self_pow₀ (by omega) one_lt_two).trans_le (Nat.le_floor (root n))

/-- Suppose that a test on a part of the truth table accepts all small circuits and rejects most strings. Then its negation is a natural
property. -/
theorem natural_property_of_test {n T : ℕ} {s : ℝ} {X : Type} [Fintype X] {part : X → Str n} (distinct : Function.Injective part)
    {test : (X → F2) → F2} (circuit : HasCirc test T) (small : T < 2 ^ n)
    (accepts : ∀ f : TruthTable n, HasSize f s → test (fun x => f (part x)) = 1) (rare : (unif (X → F2)).pr (test · = 1) ≤ 1 / 2) :
    NaturalPropertyExists n s := by
  refine ⟨fun f => test (fun x => f (part x)) + 1,
    (HasCirc.op (· + ·) (circuit.comp_proj (by fun_prop)) ((IsProj.const 1).hasCirc (s := 0))).mono small, ?_, fun f easy => ?_⟩
  · rw [pr_unif_comp (law_restrict distinct) fun t => test t + 1 = 1]
    simp only [F2.add_one_eq_one_iff, Law.pr_not]
    linarith
  · exact CharTwo.add_eq_zero.2 (accepts f easy)

/-- Boosting on a small part of the truth table would be a natural test, because few strings on that part have small circuits. -/
theorem no_natural_proofs_rules_out_learning : RulesOutLearning fun n s => ¬NaturalPropertyExists n s := by
  refine ⟨56, by omega, (eventually_square_le (q := 56) (by omega)).mono fun n ⟨large, hn, square⟩ s hs none learnable => none ?_⟩
  have room : (2 ^ (n / 56)) ^ 56 ≤ 2 ^ n := (pow_mul ..).ge.trans (Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self n 56))
  generalize 2 ^ (n / 56) = y at *
  have short : Fintype.card (Fin (y ^ 37)) ≤ 2 ^ n :=
    (Fintype.card_fin _).trans_le ((Nat.pow_le_pow_right (by omega) (by omega)).trans room)
  obtain ⟨part⟩ : Nonempty (Fin (y ^ 37) ↪ Str n) := Function.Embedding.nonempty_of_card_le (short.trans (by simp))
  have : Nonempty (Fin (y ^ 37)) := ⟨⟨0, Nat.pow_pos (by omega)⟩⟩
  obtain ⟨test, circuit, separates⟩ := learnable.boost part short large hn (hs.trans square)
  exact natural_property_of_test part.injective circuit (lt_of_lt_of_le (Nat.lt_of_succ_le (by
    rw [Fintype.card_fin, Nat.succ_eq_add_one]; monomial_bound large)) room) separates.1
    (separates.rarely_accepts (by rw [Fintype.card_fin]; monomial_bound large))

end CircuitMinimization
