import CircuitMinimization.Hints.Counting
import CircuitMinimization.Hints.Evaluation
import CircuitMinimization.Hints.Generator
import CircuitMinimization.Sums

/-! # Circular security comes for free

The scheme needs the hint problem to be hard (Generic.HintIsHard, from the project for Three XORs). A solver for it would be a learner:

1. The pseudorandom labels are a generator whose outputs have branching programs of size 2^O(s^0.55), because circuits can be
   evaluated in space close to √s (evaluation_in_small_space).
2. With this generator, a solver computes sums of polynomials over far more than s log s variables (hints_compute_sums).
3. So it counts the circuits that agree with given examples, and this is enough to learn (learnable_of_easy_sums). -/

noncomputable section
namespace CircuitMinimization
open Pke Finset Filter

/-- The logarithm of the length of the generator's key, and of the degree of the polynomial. -/
def keyBits (s : ℕ) : ℕ := (Nat.log 2 s + 1) * 5

/-- The logarithm of the size of the generator's branching programs. -/
def programBits (s : ℕ) : ℕ := ⌊(s : ℝ) ^ (11 / 20 : ℝ)⌋₊ * 3

theorem pow_le_two_pow_keyBits (s : ℕ) : s ^ 5 ≤ 2 ^ keyBits s :=
  pow_le_pow_mul (Nat.lt_pow_succ_log_self one_lt_two s).le 5

/-- The pseudorandom labels are a generator with short keys and small branching programs. -/
theorem labels_are_generator (c : ℕ) : ∀ᶠ s : ℕ in atTop, ∀ {n J L : ℕ}, n ≤ s ^ c → J ≤ s ^ 2 → PseudorandomLabels n s J L →
    Nonempty (Generator (s ^ 5) (2 ^ programBits s) L) := by
  have root := lowExp_floor_rpow (β := 11 / 20) (by norm_num)
  filter_upwards [evaluation_in_small_space c, eventually_ge_atTop 1,
    (by growth : ∀ᶠ s : ℕ in atTop, s ^ c + s ^ 2 + 3 ≤ 2 ^ ⌊(s : ℝ) ^ (11 / 20 : ℝ)⌋₊)] with s evaluation one large n J L inputs few labels
  obtain ⟨Val, program, circuit, covers⟩ := evaluation n inputs
  rw [programBits, pow_mul]
  generalize 2 ^ ⌊(s : ℝ) ^ (11 / 20 : ℝ)⌋₊ = S at *
  have keys : J * s ^ 2 ≤ s ^ 5 := by monomial_bound one
  have three : 3 ≤ S := by omega
  have : n ≤ S := by omega
  have : J ≤ S := by omega
  exact labels.generator program circuit covers keys (by monomial_bound three) (by monomial_bound three)

/-- **Proposition 11.6.** If learning is hard, then so is the hint problem, for all u from a multiple of g up to the level. -/
theorem hints_are_hard : ∃ C, ∀ c : ℕ, ∀ᶠ s : ℕ in atTop, ∀ {n v ν K g u L : ℕ} {F : LookupFormula n v ν K g}, F.IsUniversal s →
    n ≤ s ^ c → v ≤ ⌊(s : ℝ) ^ (11 / 10 : ℝ)⌋₊ → K ≤ s → ⌊(s : ℝ) ^ (9 / 10 : ℝ)⌋₊ ≤ u → C * g ≤ u → u ≤ L → L ≤ s →
    ¬HasLearner n s (2 ^ (C * L)) → Generic.HintIsHard u L := by
  obtain ⟨C₁, C₁_pos, sums⟩ := hints_compute_sums
  obtain ⟨C₂, labels⟩ := pseudorandom_labels
  refine ⟨C₂ * C₁ + 25 * C₁ + 1, fun c => ?_⟩
  have key : UpExp keyBits 0 := by unfold keyBits; growth
  have program : UpExp programBits (11 / 20) := by have := upExp_floor_rpow (β := 11 / 20) (by norm_num); unfold programBits; growth
  have program' : LowExp programBits (11 / 20) := by have := lowExp_floor_rpow (β := 11 / 20) (by norm_num); unfold programBits; growth
  have description := upExp_floor_rpow (β := 11 / 10) (by norm_num)
  have hidden := lowExp_floor_rpow (β := 9 / 10) (by norm_num)
  filter_upwards [labels_are_generator c, eventually_ge_atTop (1000 + C₂ * C₁ + 2 * C₁),
    (by growth : ∀ᶠ s : ℕ in atTop, keyBits s ≤ programBits s),
    (by growth : ∀ᶠ s : ℕ in atTop, ⌊(s : ℝ) ^ (11 / 10 : ℝ)⌋₊ ≤ s ^ 2),
    (by growth : ∀ᶠ s : ℕ in atTop, 18 * C₁ * keyBits s ≤ ⌊(s : ℝ) ^ (9 / 10 : ℝ)⌋₊),
    (by growth : ∀ᶠ s : ℕ in atTop,
      C₁ * (s + ⌊(s : ℝ) ^ (11 / 10 : ℝ)⌋₊) * programBits s * keyBits s ^ 2 ≤ ⌊(s : ℝ) ^ (9 / 10 : ℝ)⌋₊ ^ 2)]
    with s generator large order quadratic keys square n v ν K g u L F universal inputs short factors long wide u_le L_le hard
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have big : 1000 ≤ s := by omega
  have key_pos : 0 < keyBits s := Nat.mul_pos (Nat.succ_pos _) (by decide)
  have tables : C₁ * ((g + keyBits s) * 9) ≤ u := by nlinarith [Nat.zero_le (C₂ * C₁ * g), Nat.zero_le (C₁ * g)]
  have sum_le : (g + keyBits s) * 9 ≤ u := (Nat.le_mul_of_pos_left _ C₁_pos).trans tables
  have L_pos : 0 < L := by omega
  -- The generator.
  obtain ⟨J, few, ⟨labels⟩⟩ := labels (n := n) (s := s) (Nat.mul_pos C₁_pos L_pos)
    fun easy => hard (easy.mono le_rfl (pow (by nlinarith [Nat.zero_le (C₁ * L)])))
  obtain ⟨G⟩ := generator inputs (few.trans (by rw [← mul_assoc, sq]; exact Nat.mul_le_mul (by omega) L_le)) labels
  -- A solver would compute sums.
  by_contra solved
  have easy := sums (v := v) G (by omega) u_le key_pos order tables
    (le_trans (by gcongr; omega) (square.trans (Nat.pow_le_pow_left long 2)))
    ((Nat.mul_le_mul (by omega : 2 * C₁ ≤ s) L_le).trans (by monomial_bound big)) (pow_le_two_pow_keyBits s) solved
  -- And sums would give a learner.
  have below {m : ℕ} (h : m ≤ s ^ 5) : m ≤ 2 ^ (g + keyBits s) := h.trans ((pow_le_two_pow_keyBits s).trans (pow (by omega)))
  replace short := short.trans quadratic
  have g_le : g ≤ s := by omega
  rw [pow_mul 2 _ 9] at easy
  refine hard ((F.learnable_of_easy_sums (below (by monomial_bound big)) (below (by monomial_bound big))
    (below (by monomial_bound big)) (pow (by omega)) easy universal
    (le_trans (by monomial_bound big) (pow_le_two_pow_keyBits s))).mono le_rfl ?_)
  exact (mul_le_pow_add (pow_mul ..).ge (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))).trans
    (pow (by nlinarith [Nat.zero_le (C₂ * C₁ * L), Nat.le_mul_of_pos_left L C₁_pos, Nat.succ_eq_add_one (C₁ * L)]))

end CircuitMinimization
