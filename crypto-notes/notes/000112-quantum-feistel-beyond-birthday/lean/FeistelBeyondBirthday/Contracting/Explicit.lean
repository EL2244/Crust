import FeistelBeyondBirthday.Contracting.Composition
import FeistelBeyondBirthday.Contracting.Peeling
import FeistelBeyondBirthday.Contracting.Subnetwork
import FeistelBeyondBirthday.Degree
import FeistelBeyondBirthday.Degree.Independence

/-! # The explicit bound (Corollary 9.6)

The network consists of `m` subnetworks with `p` windows each, and `D = q ^ (n - g)`. Both the probability of a bad key and the sum of the
biases are series in which term `t` is a `t`-th power. Their *rate* is the base of the last term, which is the largest base. -/

noncomputable section
namespace FeistelBeyondBirthday.Contracting
open Equiv Finset Function Real

def series (first : ℕ) (rate slope D : ℝ) : ℝ := ∑ t ∈ Icc first ⌊D⌋₊, (rate * (t / D) ^ slope) ^ t

section
variable (q : ℝ) (n : ℕ) (g : ℝ) (p m : ℕ)

def subnetworkRounds : ℕ := 2 * n * p + (n + 1)

def failureRate : ℝ := exp 1 * n * (16 * exp 1 * n ^ 3) ^ (p - 1) * q ^ (4 - (p - 2) * (g - 2))

/-- A bound on the probability that a subnetwork lacks the peeling property. -/
def failureBound : ℝ := 2 * p * series 1 (failureRate q n g p) (p - 2) (q ^ (n - g))

def biasRate : ℝ :=
  exp 1 * ((n + 1) * exp 1) ^ m * (subnetworkRounds n p : ℝ) ^ (share n g * m) * q ^ (n + 2 + g - share n g * m * g)

/-- A bound on the sum of the biases. -/
def biasBound : ℝ := 4 ^ m * series 2 (biasRate q n g p m) (share n g * m - 1) (q ^ (n - g))

variable {q n g p m}

theorem failure_term (hq : 0 < q) (hn : 0 < n) (hp : 2 ≤ p) {v : ℕ} (hv : 0 < v) :
    exp 1 * n * q ^ (n + 2) / v * (16 * exp 1 * n ^ 3 * v * q ^ 2 / q ^ n) ^ (p - 1) =
      failureRate q n g p * (v / q ^ (n - g)) ^ (p - 2 : ℝ) := by
  unfold failureRate
  refine log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
  simp (disch := positivity) only [log_mul, log_div, log_pow, log_rpow]
  push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
  ring

theorem bias_term (hq : 0 < q) {t : ℕ} (ht : 0 < t) :
    exp 1 * q ^ (n + 1) / t * q ^ (n + 1) * ((n + 1) * exp 1 * (t * subnetworkRounds n p / q ^ n) ^ share n g) ^ m =
      biasRate q n g p m * (t / q ^ (n - g)) ^ (share n g * m - 1) := by
  have : 0 < subnetworkRounds n p := Nat.succ_pos _
  unfold biasRate
  refine log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
  simp (disch := positivity) only [log_mul, log_div, log_pow, log_rpow]
  push_cast
  ring

theorem sum_biases_le (hq : 0 < q) {N : ℕ} (hN : N = q ^ (n + 1)) :
    ∑ t ∈ Icc 1 ⌊q ^ (n - g)⌋₊, N.choose t * (N : ℝ) ^ t * subnetworkBias q n (subnetworkRounds n p) g t ^ (m + 1) ≤
      biasBound q n g p (m + 1) := by
  rw [← sum_subset (Icc_subset_Icc_left one_le_two) fun t h₁ h₂ => by
    obtain rfl : t = 1 := by rw [mem_Icc] at h₁ h₂; omega
    simp [subnetworkBias], biasBound, series, mul_sum]
  refine sum_le_sum fun t ht => ?_
  have two := (mem_Icc.1 ht).1
  rw [← bias_term hq (by omega), subnetworkBias, ite_eq_right (by omega), ← hN]
  set x := (n + 1) * exp 1 * (t * subnetworkRounds n p / q ^ n) ^ share n g
  calc _ ≤ (exp 1 * N / t) ^ t * N ^ t * (4 * x ^ t) ^ (m + 1) := by gcongr; exact Nat.choose_le_exp_mul_div_pow N t
    _ = _ := by rw [mul_pow 4, pow_right_comm x, mul_pow _ (x ^ _), mul_pow _ (N : ℝ), mul_left_comm]

end

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {n p m r : ℕ} {q g : ℝ} {tables : Fin r → Law (Table G n)}

/-- The parameters make sense, and the words are long enough for most keys of a subnetwork to be good. -/
structure Admissible (q : ℝ) (n : ℕ) (g : ℝ) (p : ℕ) : Prop where
  n_pos : 0 < n
  g_pos : 0 < g
  windows : 2 ≤ p
  rounds : subnetworkRounds n p ≤ q ^ g
  failure : failureBound q n g p ≤ 1 / 2

/-- Almost every key of a subnetwork is good, and good keys have small bias. -/
theorem Admissible.one_subnetwork (h : Admissible q n g p) (hq : Fintype.card G = q) :
    GoodKeysHaveBias G n ⌊q ^ (n - g)⌋₊ (subnetworkRounds n p) (failureBound q n g p) (subnetworkBias q n (subnetworkRounds n p) g) := by
  intro tables indep
  have pos : 0 < q := hq ▸ Nat.cast_pos.2 Fintype.card_pos
  have likely : 1 - failureBound q n g p ≤ (Law.pi tables).pr (Peels (2 * n * p) ⌊q ^ (n - g)⌋₊) := by
    have := pr_not_peels_le indep h.windows (Nat.le_add_right _ _)
    rw [hq, Law.pr_not, sum_congr rfl fun v hv => by rw [failure_term (g := g) pos h.n_pos h.windows (mem_Icc.1 hv).1]] at this
    exact sub_le_comm.1 this
  have half : 1 / 2 ≤ (Law.pi tables).pr (Peels (2 * n * p) ⌊q ^ (n - g)⌋₊) := by linarith [h.failure]
  subst hq
  exact ⟨_, one_half_pos.trans_le half, likely, fun t ht =>
    subnetwork_bias indep h.g_pos (by nlinarith [h.windows]) h.rounds
      ((Nat.le_floor_iff (by positivity)).1 (mem_Icc.1 ht).2) half ht⟩

/-- **Several subnetworks** (Corollary 9.6). -/
theorem Admissible.several_subnetworks (h : Admissible q n g p) (hq : Fintype.card G = q) (hm : 0 < m)
    (hr : m * subnetworkRounds n p ≤ r) (indep : ∀ j, (tables j).KWiseUniform ⌊q ^ (n - g)⌋₊) :
    ∃ good, 0 < (Law.pi tables).pr good ∧ 1 - m * failureBound q n g p ≤ (Law.pi tables).pr good ∧
      BiasSumAtMost (((Law.pi tables).cond good).map (network contractingRound)) ⌊q ^ (n - g)⌋₊ (biasBound q n g p m) := by
  have pos : 0 < q := hq ▸ Nat.cast_pos.2 Fintype.card_pos
  have nonneg := subnetworkBias_nonneg pos.le n (subnetworkRounds n p) g
  obtain ⟨good, possible, likely, bias⟩ := (h.one_subnetwork hq).pow nonneg hr tables indep
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm.ne'
  exact ⟨good, possible, likely, _, fun t ht => ⟨pow_nonneg (nonneg t) _, bias t ht⟩, sum_biases_le pos (by simp [hq])⟩

/-- The advantage is at most the probability of a bad key plus the square root of the sum of the biases. -/
theorem Admissible.resists (h : Admissible q n g p) (hq : Fintype.card G = q) (hm : 0 < m) (hr : m * subnetworkRounds n p ≤ r)
    (indep : ∀ j, (tables j).KWiseUniform ⌊q ^ (n - g)⌋₊) {a : ℝ} (ha : 0 ≤ a) (small : biasBound q n g p m ≤ a ^ 2) :
    Resists ((Law.pi tables).map (network contractingRound)) (⌊q ^ (n - g)⌋₊ / 2) (m * failureBound q n g p + a) := by
  obtain ⟨good, -, likely, β, bias, sum⟩ := h.several_subnetworks hq hm hr indep
  exact (BiasSumAtMost.resists ⟨β, bias, sum.trans small⟩ ha).of_close
    (((close_cond _ good).map _).mono (by rw [Law.pr_not]; linarith))

end FeistelBeyondBirthday.Contracting
