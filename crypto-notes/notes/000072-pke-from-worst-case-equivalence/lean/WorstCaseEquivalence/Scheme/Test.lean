import WorstCaseEquivalence.Scheme.Hashing

/-!
# Every attacker tells lossy matrices from uniform ones (Lemma 6.3)

The test `T(A)` completes `A` to a public key with a uniform `P`, runs one chosen-plaintext attack, and accepts if the guess is
correct. The bounds are on statistical distances, so they hold for any attacker whatever, classical or quantum.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography Filter Scheme

variable {n : ℕ}

/-- An attacker as seen from the outside. It names two messages once, and gets one ciphertext in reply. -/
structure Behavior (n : ℕ) where
  /-- The probability of the guess 1, if a pair of messages `μ` would be answered with `reply μ`. -/
  guessesOne (pk : PublicKey n) (reply : (F2 → Str n) → Ciphertext n) : ℝ
  isProbability (pk reply) : guessesOne pk reply ∈ Set.Icc 0 1
  /-- The attacker sees only the reply to the messages that it names. -/
  asksOnce (pk) : ∃ weight : (F2 → Str n) → Ciphertext n → ℝ, ∀ reply, guessesOne pk reply = ∑ μ, weight μ (reply μ)

namespace Behavior
variable (B : Behavior n)

/-- The probability of a correct guess, for a given key and blank. -/
def wins (pk : PublicKey n) (x : Ciphertext n) : ℝ :=
  (1 - B.guessesOne pk (fun μ => fillIn x (μ 0)) + B.guessesOne pk fun μ => fillIn x (μ 1)) / 2

/-- The probability of a correct guess in a real attack. -/
def success : ℝ := (scheme n).gen.ex fun keys => (blank keys.1).ex (B.wins keys.1)

/-- `Pr[T(A) = 1]`. -/
def test (A : KeyMatrix n) : ℝ := (unif _).ex fun P => (blank (A, P)).ex (B.wins (A, P))

theorem wins_mem (pk x) : B.wins pk x ∈ Set.Icc 0 1 := by
  obtain ⟨_, _⟩ := B.isProbability pk fun μ => fillIn x (μ 0)
  obtain ⟨_, _⟩ := B.isProbability pk fun μ => fillIn x (μ 1)
  constructor <;> rw [wins] <;> linarith

/-- A uniform pad hides the message perfectly. -/
theorem ex_wins_idealBlank (pk : PublicKey n) (A : KeyMatrix n) : (idealBlank A).ex (B.wins pk) = 1 / 2 := by
  have hidden (μ : Str n) (φ : Ciphertext n → ℝ) : ((idealBlank A).ex fun x => φ (fillIn x μ)) = (idealBlank A).ex φ := by
    simp only [idealBlank, Law.ex_prod, fillIn]
    exact Law.ex_congr _ fun c => ex_unif_equiv (Equiv.subLeft _) fun z => φ (c, z)
  obtain ⟨weight, eq⟩ := B.asksOnce pk
  unfold wins
  simp only [Law.ex_div_const, Law.ex_add, Law.ex_sub, eq, Law.ex_sum, hidden _ (weight _), Law.ex_const, sub_add_cancel]

/-- **Lemma 6.3(a).** On a uniform matrix, the test accepts about as often as a real attack succeeds. -/
theorem test_uniform : ∀ᶠ n in atTop, ∀ B : Behavior n, |B.success - (unif _).ex B.test| ≤ 1 / 2 ^ n ^ 2 :=
  publicKey_nearly_uniform.mono fun n close B => by
    have := close.abs_ex_sub_le (φ := fun pk => (blank pk).ex (B.wins pk))
      (fun _ => Law.const_le_ex _ fun _ => (B.wins_mem _ _).1) fun _ => Law.ex_le_const _ fun _ => (B.wins_mem _ _).2
    rwa [ex_unif_pair] at this

/-- **Lemma 6.3(b).** On a lossy matrix, the test is almost a fair coin. -/
theorem test_lossy : ∀ᶠ n : ℕ in atTop, ∀ (B : Behavior n) A, IsLossy A → |B.test A - 1 / 2| ≤ 2 ^ (-(n ^ 2 / 4) : ℝ) :=
  pad_nearly_uniform.mono fun n close B A lossy => by
    have := (close A lossy).abs_ex_sub_le (φ := fun v => B.wins (A, v.1) v.2) (fun _ => (B.wins_mem _ _).1)
      fun _ => (B.wins_mem _ _).2
    rwa [Law.ex_prod, Law.ex_congr _ fun P => B.ex_wins_idealBlank (A, P) A, Law.ex_const] at this

/-- So any close implementation of the test separates uniform matrices from lossy ones. -/
theorem separates : ∀ᶠ n in atTop, ∀ (B : Behavior n) (T : Test n),
    (∀ A, |(T A).pr (· = 1) - B.test A| ≤ 1 / 2 ^ n ^ 2) → Separates T |B.success - 1 / 2| := by
  have small : ∀ᶠ n : ℕ in atTop, (1 / 2 ^ n ^ 2 + 1 / 2 ^ n ^ 2 : ℝ) ≤ 1 / 2 ^ (2 * n) ∧
      (1 / 2 ^ n ^ 2 + 2 ^ (-(n ^ 2 / 4) : ℝ) : ℝ) ≤ 1 / 2 ^ (2 * n) := by
    simp only [one_div_two_pow_eq_rpow]
    growth
  filter_upwards [test_uniform, test_lossy, small] with n uniform lossy small B T close
  constructor
  · have near : |((unif _).bind T).pr (· = 1) - (unif _).ex B.test| ≤ _ := (unif _).abs_ex_sub_le_const close
    rw [abs_sub_comm] at near
    linarith [uniform B, abs_sub_le B.success ((unif _).ex B.test) (1 / 2),
      abs_sub_le ((unif _).ex B.test) (((unif _).bind T).pr (· = 1)) (1 / 2), small.1]
  · exact fun A h => (abs_sub_le _ _ _).trans ((add_le_add (close A) (lossy B A h)).trans small.2)

end Behavior

/-! ## Running the test

The challenger tosses all its coins first: the rest of the key, the blank, and the bit that is to be guessed. -/

/-- The challenger's coins. -/
abbrev Deal (n : ℕ) : Type := PublicKey n × Ciphertext n × F2

def deal (A : KeyMatrix n) : Law (Deal n) :=
  (unif _).bind fun P => (blank (A, P)).bind fun x => (unif F2).map fun b => ((A, P), x, b)

/-- `play v` is the attacker's guess, when the challenger has the coins `v`. -/
def Behavior.IsPlayedBy (B : Behavior n) (play : Deal n → Law F2) : Prop :=
  ∀ pk x b, (play (pk, x, b)).pr (· = 1) = B.guessesOne pk fun μ => fillIn x (μ b)

/-- The test, with the challenger's coins drawn by `coins`. -/
def testWith (coins : KeyMatrix n → Law (Deal n)) (play : Deal n → Law F2) : Test n :=
  fun A => (coins A).bind fun v => (play v).map fun guess => if guess = v.2.2 then 1 else 0

theorem pr_bit_zero (μ : Law F2) : μ.pr (· = 0) = 1 - μ.pr (· = 1) := (μ.pr_congr (by decide)).trans (μ.pr_not _)

/-- **Lemma 6.3,** for a challenger that has only fair coins. -/
theorem testWith_separates : ∀ᶠ n in atTop, ∀ (B : Behavior n) coins play, (∀ A, Close (1 / 2 ^ n ^ 2) (coins A) (deal A)) →
    B.IsPlayedBy play → Separates (testWith coins play) |B.success - 1 / 2| := by
  refine Behavior.separates.mono fun n separates B coins play close plays => separates B _ fun A => ?_
  have exact : (testWith deal play A).pr (· = 1) = B.test A := by
    refine Law.ex_congr (unif _) fun P => Law.ex_congr (blank _) fun x => ?_
    show ((unif F2).ex fun b => (play ((A, P), x, b)).pr fun guess => (if guess = b then 1 else 0 : F2) = 1) = _
    simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not]
    rw [ex_unif_F2, pr_bit_zero, plays, plays, Behavior.wins]
  exact exact ▸ (close A).bind_left _ _

end WorstCaseEquivalence
