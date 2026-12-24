import CostOfPrivacy.Counting.AlmostAll
import Shared.Probability.Coupling
import Shared.Probability.RandomSubsets

/-!
# A window in the referee's table (Theorem 10.2, Step 2 and inequality (10.2))

A window is a set of messages for each party. Each value of the common randomness places a patch of the truth table
in it. We choose the window at random. By privacy, inputs with the same output are about equally likely to fall in
the window, so the patches cannot all crowd into a small part of the truth table.
-/

noncomputable section

namespace CostOfPrivacy.TwoMessages

open Finset Classical

variable {n : ℕ} {π : PSM 2 n} {f : Fn 2 n} {γ δ ε t : ℝ}

/-- Some rows and some columns of the referee's table. -/
abbrev Window (π : PSM 2 n) := ∀ i, Finset (π.Msg i)

namespace Window

variable (W : Window π)

/-- The pair of messages `m` is a cell of the window. -/
def Has (m : ∀ i, π.Msg i) : Prop := ∀ i, m i ∈ W i

/-- The inputs of party `i` whose message passes through the window, when the randomness is `r`. -/
def side (r : π.Rand) (i : Fin 2) : Finset (Str n) := {y | π.enc i y r ∈ W i}

/-- The rectangle of the truth table with those two sides. -/
def patch (r : π.Rand) : Finset (Inputs 2 n) := {x | W.Has fun i => π.enc i (x i) r}

/-- The entries of the patch that the referee gets wrong. -/
def errors (f : Fn 2 n) (r : π.Rand) : Finset (Inputs 2 n) :=
  {x | (W.Has fun i => π.enc i (x i) r) ∧ π.dec (fun i => π.enc i (x i) r) ≠ f x}

/-- How many new entries a patch must give to pay for its labels and its errors. -/
def price (f : Fn 2 n) (γ t : ℝ) (r : π.Rand) : ℝ :=
  γ * t / 16 * ∑ i, (#(W.side r i) : ℝ) + (2 + γ) * #(W.errors f r)

/-- Until a `γ / 8` fraction of the truth table is known, some patch is worth its price. -/
def IsRich (f : Fn 2 n) (γ t : ℝ) : Prop :=
  ∀ known : Finset (Inputs 2 n), #known ≤ γ * (2 ^ n) ^ 2 / 8 → ∃ r, W.price f γ t r < #(W.patch r \ known)

end Window

local instance (i : Fin 2) : Fintype (π.Msg i) := Fintype.ofFinite _

/-- The mass that two distributions of messages have in common inside the window. -/
def overlap (μ ν : Law (∀ i, π.Msg i)) (W : Window π) : ℝ :=
  ∑ m, min (μ.mass m) (ν.mass m) * if W.Has m then 1 else 0

theorem overlap_le (μ ν : Law (∀ i, π.Msg i)) (W : Window π) :
    overlap μ ν W ≤ μ.pr W.Has ∧ overlap μ ν W ≤ ν.pr W.Has := by
  rw [Law.pr_eq, Law.pr_eq, Law.ex_eq_sum_mass, Law.ex_eq_sum_mass]
  constructor <;> exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (by simp) (by positivity)

/-- The paper's `Φ`, a lower bound on the mean profit of a patch, whichever entries are already known. -/
def profit (f : Fn 2 n) (simulated : Bit → Law (∀ i, π.Msg i)) (γ t : ℝ) (W : Window π) : ℝ :=
  ∑ x, overlap (π.messages x) (simulated (f x)) W - γ * (2 ^ n) ^ 2 / 8 * ∑ b, (simulated b).pr W.Has -
    π.rand.ex (W.price f γ t)

theorem isRich_of_profit_pos {simulated : Bit → Law (∀ i, π.Msg i)} {W : Window π}
    (h : 0 < profit f simulated γ t W) : W.IsRich f γ t := by
  intro known small
  have fresh : (π.rand.ex fun r => #(W.patch r \ known)) = ∑ x ∈ knownᶜ, (π.messages x).pr W.Has := by
    refine (Law.ex_congr _ fun r => ?_).trans (π.rand.ex_card_filter knownᶜ fun x r => W.Has fun i => π.enc i (x i) r)
    congr 2; ext; simp [Window.patch, and_comm]
  have outside := sum_le_sum fun x (_ : x ∈ knownᶜ) => (overlap_le (π.messages x) (simulated (f x)) W).1
  have inside : ∑ x ∈ known, overlap (π.messages x) (simulated (f x)) W ≤
      γ * (2 ^ n) ^ 2 / 8 * ∑ b, (simulated b).pr W.Has := by
    have nonneg (b) (_ : b ∈ univ) := (simulated b).pr_nonneg W.Has
    refine (sum_le_sum fun x _ => (overlap_le _ _ W).2.trans (single_le_sum nonneg (mem_univ (f x)))).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right small (sum_nonneg nonneg)
  obtain ⟨r, hr⟩ := π.rand.exists_ex_le fun r => #(W.patch r \ known) - W.price f γ t r
  rw [Law.ex_sub, fresh] at hr
  rw [profit, ← sum_add_sum_compl known] at h
  exact ⟨r, by linarith⟩

section RandomWindow

variable {choose : ∀ i, Law (Finset (π.Msg i))} {p : Fin 2 → ℝ} (keeps : ∀ i m, (choose i).pr (m ∈ ·) = p i)
include keeps

theorem pr_has (m : ∀ i, π.Msg i) : (Law.pi choose).pr (Window.Has · m) = p 0 * p 1 := by
  rw [← keeps 0 (m 0), ← keeps 1 (m 1)]
  exact (Law.pr_pi_forall choose fun i s => m i ∈ s).trans (Fin.prod_univ_two _)

theorem ex_overlap (μ ν : Law (∀ i, π.Msg i)) :
    (Law.pi choose).ex (overlap μ ν) = (1 - statDist μ ν) * (p 0 * p 1) := by
  unfold overlap
  simp only [Law.ex_sum, Law.ex_const_mul, ← Law.pr_eq, pr_has keeps, ← sum_mul]
  rw [sum_min_mass (subset_univ _) (subset_univ _)]

theorem ex_pr_has_and (μ : Law (∀ i, π.Msg i)) (E : (∀ i, π.Msg i) → Prop) :
    ((Law.pi choose).ex fun W => μ.pr fun m => Window.Has W m ∧ E m) = μ.pr E * (p 0 * p 1) := by
  simp only [Law.pr_eq μ]
  rw [Law.ex_comm, ← Law.ex_mul_const]
  refine Law.ex_congr _ fun m => ?_
  by_cases h : E m <;> simp [h, ← Law.pr_eq, pr_has keeps]

theorem ex_side (r : π.Rand) (i : Fin 2) : ((Law.pi choose).ex fun W => #(Window.side W r i)) = 2 ^ n * p i := by
  simp only [Window.side]
  rw [Law.ex_card_filter, sum_congr rfl fun y _ => (Law.pr_pi_apply choose i (π.enc i y r ∈ ·)).trans (keeps i _)]
  simp

theorem ex_errors_le (correct : π.Correct f δ) (nonneg : 0 ≤ p 0 * p 1) :
    ((Law.pi choose).ex fun W => π.rand.ex fun r => #(Window.errors W f r)) ≤ (2 ^ n) ^ 2 * (δ * (p 0 * p 1)) := by
  calc _ = (Law.pi choose).ex fun W => ∑ x, (π.messages x).pr fun m => Window.Has W m ∧ π.dec m ≠ f x :=
        Law.ex_congr _ fun W => Law.ex_card_filter _ _ _
    _ ≤ ∑ _x : Inputs 2 n, δ * (p 0 * p 1) := by
        simp only [Law.ex_sum, ex_pr_has_and keeps]
        exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (correct x) nonneg
    _ = _ := by rw [sum_const, card_univ, card_inputs, nsmul_eq_mul]; push_cast; rfl

/-- A window that keeps each message with probability at least `t / 2ⁿ` is profitable on average. -/
theorem ex_profit_pos (correct : π.Correct f δ) {simulated : Bit → Law (∀ i, π.Msg i)}
    (close : ∀ x, statDist (π.messages x) (simulated (f x)) ≤ ε) (hγ : γ = 1 - 2 * δ - ε) (pos : 0 < γ) (ht : 0 < t)
    (dense : ∀ i, t ≤ 2 ^ n * p i) : 0 < (Law.pi choose).ex (profit f simulated γ t) := by
  have p_pos (i) : 0 < p i := pos_of_mul_pos_right (ht.trans_le (dense i)) (by positivity)
  have ρ_pos := mul_pos (p_pos 0) (p_pos 1)
  have common : (2 ^ n) ^ 2 * ((1 - ε) * (p 0 * p 1)) ≤
      (Law.pi choose).ex fun W => ∑ x, overlap (π.messages x) (simulated (f x)) W := by
    simp only [Law.ex_sum, ex_overlap keeps]
    refine le_of_eq_of_le ?_ (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (sub_le_sub_left (close x) 1) ρ_pos.le)
    rw [sum_const, card_univ, card_inputs, nsmul_eq_mul]; push_cast; rfl
  have crowding : ((Law.pi choose).ex fun W => ∑ b, (simulated b).pr (Window.Has W)) = 2 * (p 0 * p 1) := by
    have each (b) := ex_pr_has_and keeps (simulated b) fun _ => True
    simp only [and_true, Law.pr_true, one_mul] at each
    simp [Law.ex_sum, each]
  have sides : ((Law.pi choose).ex fun W => π.rand.ex fun r => ∑ i, (#(Window.side W r i) : ℝ)) =
      2 ^ n * p 0 + 2 ^ n * p 1 := by
    rw [Law.ex_comm]
    simp only [Fin.sum_univ_two, Law.ex_add, ex_side keeps, Law.ex_const]
  -- Both sides of a patch have at least `t` lines on average, so its perimeter is small next to its area.
  have perimeter (i j) : γ * (t * (2 ^ n * p j)) ≤ γ * (2 ^ n * p i * (2 ^ n * p j)) := by
    have := p_pos j
    gcongr; exact dense i
  have errors := mul_le_mul_of_nonneg_left (ex_errors_le keeps correct ρ_pos.le) (by positivity : 0 ≤ 2 + γ)
  have margin : 0 < (2 ^ n) ^ 2 * (p 0 * p 1) * γ * (5 / 8 - δ) :=
    mul_pos (by positivity) (by linarith [(statDist_nonneg _ _).trans (close 0)])
  obtain rfl : ε = 1 - 2 * δ - γ := by linarith
  unfold profit Window.price
  simp only [Law.ex_sub, Law.ex_add, Law.ex_const_mul]
  rw [crowding, sides]
  linarith [perimeter 0 1, perimeter 1 0]

end RandomWindow

/-- **A rich window exists**, of any size that keeps at least a `t / 2ⁿ` fraction of each party's messages. -/
theorem exists_rich_window (correct : π.Correct f δ) (privacy : π.Private f ε) (hγ : γ = 1 - 2 * δ - ε) (pos : 0 < γ)
    (ht : 0 < t) (size : Fin 2 → ℕ) (fits : ∀ i, size i ≤ Nat.card (π.Msg i))
    (dense : ∀ i, t ≤ 2 ^ n * (size i / Nat.card (π.Msg i))) :
    ∃ W : Window π, (∀ i, #(W i) = size i) ∧ W.IsRich f γ t := by
  obtain ⟨simulated, close⟩ := privacy
  let choose (i) : Law (Finset (π.Msg i)) :=
    unifOn (univ.powersetCard (size i)) (powersetCard_nonempty.2 (by simpa using fits i))
  have keeps (i m) : (choose i).pr (m ∈ ·) = size i / Nat.card (π.Msg i) := by
    simp [choose, pr_powersetCard_mem _ (mem_univ m)]
  obtain ⟨W, possible, good⟩ := (Law.pi choose).exists_mem_ex_le (profit f simulated γ t)
  exact ⟨W, by simpa [choose] using possible,
    isRich_of_profit_pos ((ex_profit_pos keeps correct close hγ pos ht dense).trans_le good)⟩

end CostOfPrivacy.TwoMessages
