import LpnObfuscation.Statements
import LpnObfuscation.Conclusions.ConstantRate
import LpnObfuscation.Conclusions.LowRate
import Shared.Cryptography.Levels

/-! # The theorems of the introduction

They follow from the exact statements, `low_rate` and `constant_rate`, by using the assumption only at dimensions that are
powers of two. -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography Filter

namespace Attackers
variable {V : Attackers} {Q : ℕ → ℕ} {μ : ℕ → ℝ}

/-- LPN in dimension `D`, with `Q D` samples at the rate `μ D`, is hard for the size `S` and the advantage `ε`. -/
def Hard (V : Attackers) (Q : ℕ → ℕ) (μ : ℕ → ℝ) (D S : ℕ) (ε : ℝ) : Prop :=
  V.Indist S ε (lpn D (Q D) (μ D)).sample (unif _)

theorem decisionHard_eq : (fun D => (lpn D (Q D) (μ D)).DecisionHard) = classical.Hard Q μ := by
  funext D S ε
  exact congrArg (Cryptography.Indist S ε _) unif_prod_unif

theorem lpnHard_of_atSize {S : ℕ → ℕ} (h : AtSize S (V.Hard Q μ)) {L : ℕ → ℕ} (level : ∀ x, S (2 ^ x) = 2 ^ L x) :
    ∀ᶠ x in atTop, V.LpnHard (2 ^ x) (Q (2 ^ x)) (μ (2 ^ x)) (L x) := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two).eventually h] with x hard
  simpa only [level, Nat.cast_pow, Nat.cast_ofNat, Hard, LpnHard] using hard

theorem lpnHard_of_subexponential (h : Subexponentially (V.Hard Q μ)) :
    ∃ r ≥ 1, ∀ᶠ x in atTop, V.LpnHard (2 ^ x) (Q (2 ^ x)) (μ (2 ^ x)) (2 ^ (x / r)) := by
  obtain ⟨r, h⟩ := (subexponentially_iff (P := V.Hard Q μ) fun _ _ _ _ _ => Attackers.Indist.mono).1 h
  refine ⟨r + 1, by omega, ?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two).eventually h] with x hard
  have root : (2 ^ (x / (r + 1))) ^ r ≤ 2 ^ x := by
    rw [← pow_mul]; exact two_pow_le ((Nat.mul_le_mul_left _ r.le_succ).trans (Nat.div_mul_le_self ..))
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Hard, LpnHard] using hard _ root

/-- At the dimension `D = 2 ^ (q ζ)`, with `q = ⌈1 / δ⌉`, the rate `D ^ -δ` is at most `2 ^ -ζ`. -/
theorem inverse_polynomial_rate (V : Attackers) {δ : ℝ} (pos : 0 < δ) : ∃ C : ℕ,
    (Polynomially (V.Hard (· ^ C) (· ^ (-δ))) → V.PolynomialConclusions) ∧
    (Subexponentially (V.Hard (· ^ C) (· ^ (-δ))) → V.SubexponentialConclusions) := by
  obtain ⟨q, hq, enough⟩ : ∃ q : ℕ, 1 ≤ q ∧ 1 ≤ q * δ :=
    ⟨⌈1 / δ⌉₊, Nat.ceil_pos.2 (by positivity), (div_le_iff₀ pos).1 (Nat.le_ceil _)⟩
  have rate (ζ : ℕ) : ((2 ^ (q * ζ) : ℕ) : ℝ) ^ (-δ) ≤ 1 / 2 ^ ζ := by
    rw [Nat.cast_pow, Nat.cast_ofNat, one_div, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_neg zero_le_two]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; nlinarith [(Nat.cast_nonneg ζ : (0 : ℝ) ≤ ζ)])
  obtain ⟨C, theorem_7_3⟩ := (low_rate V q hq).exists
  obtain ⟨polynomial, subexponential⟩ := theorem_7_3 _ fun ζ _ => ⟨by positivity, rate ζ⟩
  have larger (ζ : ℕ) : ζ ≤ q * ζ := Nat.le_mul_of_pos_left ζ hq
  have grows : Tendsto (q * ·) atTop atTop := tendsto_atTop_mono larger tendsto_id
  have fewer (ζ : ℕ) : 2 ^ (C * ζ) ≤ (2 ^ (q * ζ)) ^ C := by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (two_pow_le (larger ζ)) C
  refine ⟨C, fun hard => polynomial fun i => ?_, fun hard => ?_⟩
  · filter_upwards [grows.eventually (lpnHard_of_atSize (hard i) (L := (i * ·)) fun x => (pow_mul' ..).symm)] with ζ hard
    exact hard.mono (fewer ζ) (Nat.mul_le_mul_left i (larger ζ))
  · obtain ⟨r, hr, hard⟩ := lpnHard_of_subexponential hard
    exact subexponential r hr <| (grows.eventually hard).mono fun ζ hard =>
      hard.mono (fewer ζ) (two_pow_le (Nat.div_le_div_right (larger ζ)))

end Attackers
open Attackers

/-- **Theorem 1.1.** -/
theorem main_theorem : MainTheorem := fun δ pos _ => by
  obtain ⟨C, -, conclusions⟩ := classical.inverse_polynomial_rate pos
  refine ⟨C, fun hard => ?_⟩
  obtain ⟨p, O, runs, good⟩ := (conclusions (decisionHard_eq ▸ hard)).obfuscation.plain
  exact ⟨p, O, obfuscatorRunsIn_one_iff.1 runs, good⟩

/-- **Theorem 1.1 for quantum attackers.** -/
theorem quantum_main_theorem : QuantumMainTheorem := fun gates advice finite δ pos _ => by
  obtain ⟨C, -, conclusions⟩ := (quantum gates finite advice).inverse_polynomial_rate pos
  refine ⟨C, fun hard => ?_⟩
  obtain ⟨p, O, runs, good⟩ := (conclusions hard).obfuscation.plain
  exact ⟨p, O, obfuscatorRunsIn_one_iff.1 runs, good⟩

/-- **Encryption from polynomial hardness.** -/
theorem encryption_theorem : EncryptionTheorem := fun δ pos _ => by
  obtain ⟨C, conclusions, -⟩ := classical.inverse_polynomial_rate pos
  exact ⟨C, fun hard => (conclusions (decisionHard_eq ▸ hard)).encryption⟩

/-- **Theorem 1.2.** -/
theorem constant_rate_theorem : ConstantRateTheorem := by
  obtain ⟨A, pos, -, corollary⟩ := constant_rate
  have dyadic (A x : ℕ) : quasiPolynomial A (2 ^ x) = 2 ^ x ^ A := by rw [quasiPolynomial, Nat.log2_two_pow]
  refine ⟨A, fun μ nonneg lt => ?_⟩
  have obfuscation (V : Attackers) (hard : Subexponentially (V.Hard (quasiPolynomial A) fun _ => μ)) :
      V.Obfuscation (quasiPolynomial A) := by
    obtain ⟨r, hr, hard⟩ := lpnHard_of_subexponential hard
    exact (corollary μ nonneg lt).obfuscation V r hr (by simpa only [dyadic] using hard)
  dsimp only
  rw [decisionHard_eq (μ := fun _ => μ)]
  refine ⟨fun hard => (obfuscation classical hard).plain,
    fun gates advice finite hard => (obfuscation (quantum gates finite advice) hard).plain, fun hard => ?_⟩
  -- An exponent `β` between 1 and `1 + 1 / A` gives more than polynomial security.
  obtain ⟨β, above, below⟩ := exists_between (show (1 : ℝ) < (A + 1 : ℕ) / A from (one_lt_div (by positivity)).2 (by simp))
  obtain ⟨p, s, c, E, efficient, secure⟩ := (corollary μ nonneg lt).encryption classical (A + 1) A.lt_succ_self
    (by simpa only [dyadic] using lpnHard_of_atSize hard (dyadic (A + 1))) β below
  refine ⟨p, s, c, E, efficient, fun i => secure.of_le
    (fun _ _ _ _ _ h hS hε => ⟨le_trans h.1 hε, h.2.mono hS hε⟩) ?_⟩
  filter_upwards [show ∀ᶠ n : ℕ in atTop, 0 < n ∧ (n.log2 + 1) * i ≤ ⌊(n.log2 : ℝ) ^ β⌋₊ by growth] with n ⟨pos, room⟩
  exact ⟨Nat.pow_pos pos, (Nat.pow_le_pow_left Nat.lt_log2_self.le i).trans ((pow_mul ..).ge.trans (two_pow_le room))⟩

end LpnObfuscation
