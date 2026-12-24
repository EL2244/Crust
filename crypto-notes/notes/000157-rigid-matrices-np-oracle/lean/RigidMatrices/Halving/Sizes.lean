import RigidMatrices.Checking
import RigidMatrices.Halving.Reduction
import RigidMatrices.Universal.Margin

/-!
# The sizes of the systems

All losses are bounded by a factor `2 ^ u`, where `u` is a large multiple of `√ν`. The verifier is `2 ^ u` times smaller
than a stack, and the initial system is `2 ^ u` times larger, so there are `2 u` rounds. A stack is cut into `2 ^ (6 u)`
families, which makes the few dense equations negligible.

The systems are numbered by the number `t` of rounds that remain.
-/

noncomputable section

namespace RigidMatrices

open Filter

/-- The number of colors in Behrend's coloring. The initial system loses a constant power of it. -/
def colors (ν : ℕ) : ℕ := 2 ^ (5 * (ν.sqrt + 1))

theorem add_two_le_two_pow (ν : ℕ) : ν + 2 ≤ 2 ^ (2 * (ν.sqrt + 1)) := by
  rw [Nat.two_mul, Nat.pow_add]
  exact Nat.lt_of_le_of_lt ν.lt_succ_sqrt (Nat.mul_self_lt_mul_self Nat.lt_two_pow_self)

private theorem two_pow_le {a b : ℕ} (le : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right Nat.two_pos le

theorem lt_colors (ν : ℕ) : ν < colors ν :=
  Nat.lt_of_succ_lt ((add_two_le_two_pow ν).trans (two_pow_le (by omega)))

theorem two_pow_margin_le_colors (ν : ℕ) : 2 ^ margin ν ≤ colors ν := two_pow_le (by unfold margin; omega)

/-- A round packs `2 ^ κ` factors side by side, and `u = A (√ν + 1)`. -/
structure Rounds where
  (κ A : ℕ)

namespace Rounds

variable (σ : Rounds) (ν t : ℕ)

/-- The number `u`. -/
def unit : ℕ := σ.A * (ν.sqrt + 1)

/-- The number of rounds. -/
def rounds : ℕ := 2 * σ.unit ν

/-- A stack has `2 ^ μ` matrices. -/
abbrev μ : ℕ := 6 * σ.unit ν + σ.κ * σ.rounds ν

/-- The verifier has size `2 ^ m · N²`. -/
def m : ℕ := 5 * σ.unit ν + σ.κ * σ.rounds ν

/-- The number of equations. Each is a family of `2 ^ (κ t)`, so each round halves the total. -/
def equations : ℕ := 2 ^ (σ.m ν + t - σ.κ * t)

/-- The number of dense equations. Each round doubles their total. -/
def dense : ℕ := 2 ^ (σ.unit ν + (σ.κ * σ.rounds ν - σ.κ * t) + (σ.rounds ν - t))

/-- `N` is so large that even the initial system has at most `N` matrices. -/
def Large : Prop := σ.μ ν + σ.unit ν ≤ ν

@[checkable] theorem logarithmic_unit : Logarithmic fun ν => σ.unit ν :=
  ⟨σ.A, fun ν => Nat.mul_le_mul_left _ (Nat.succ_le_succ ν.sqrt_le_self)⟩

theorem eventually_large : ∀ᶠ ν in atTop, σ.Large ν :=
  (eventually_mul_sqrt_le ((7 + 2 * σ.κ) * σ.A)).mono fun _ => le_of_eq_of_le (by simp only [μ, rounds, unit]; ring)

variable {σ ν t}

/-- Consecutive systems have the sizes that a round asks for. -/
theorem roundSizes {c : ℕ} (large : σ.κ + 2 * c ≤ σ.A) (lt : t < σ.rounds ν) :
    RoundSizes σ.κ c ν (σ.equations ν (t + 1)) (σ.dense ν (t + 1)) (σ.equations ν t) (σ.dense ν t) := by
  have bits : σ.κ * t + σ.κ ≤ σ.κ * σ.rounds ν := Nat.mul_le_mul_left σ.κ (show t + 1 ≤ _ from lt)
  have rounds_eq : σ.rounds ν = 2 * σ.unit ν := rfl
  have unit_large : σ.A ≤ σ.unit ν := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have polylog : (ν + 2) ^ c ≤ σ.dense ν (t + 1) := by
    have : 2 * (ν.sqrt + 1) * c ≤ σ.unit ν := by rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_right _ (by omega)
    exact (Nat.pow_le_pow_left (add_two_le_two_pow ν) c).trans (Nat.pow_mul .. ▸ two_pow_le (by omega))
  refine ⟨?_, (Nat.mul_le_mul_left _ (Nat.add_le_add_left polylog _)).trans ?_,
    (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := c)).le).trans ?_⟩
  all_goals
    simp only [equations, dense, ← Nat.two_mul, ← Nat.pow_succ', ← Nat.pow_add]
    exact two_pow_le (by simp only [m, Nat.mul_succ]; omega)

/-- No system has more than `2 ^ O(√ν)` matrices. -/
theorem total_le (le : t ≤ σ.rounds ν) :
    σ.equations ν t * 2 ^ (σ.κ * t) ≤ 2 ^ ((7 + 2 * σ.κ) * σ.A * (ν.sqrt + 1)) := by
  have := Nat.mul_le_mul_left σ.κ le
  have : σ.m ν + σ.rounds ν = (7 + 2 * σ.κ) * σ.A * (ν.sqrt + 1) := by simp only [m, rounds, unit]; ring
  rw [equations, ← Nat.pow_add]
  exact two_pow_le (by simp only [m] at *; omega)

/-- The initial system fits, if `A` is large. It has `2 ^ (6 u)` equations and one that is dense, times the loss. -/
theorem initial_fits {c l : ℕ} (large : 6 * c + (l + 1) ≤ σ.A) (ν : ℕ) :
    (colors ν + 2) ^ c * 1 ≤ σ.dense ν (σ.rounds ν) ∧
      l * ((colors ν + 2) ^ c * (2 ^ (6 * σ.unit ν) + 1)) < σ.equations ν (σ.rounds ν) := by
  have rounds_eq : σ.rounds ν = 2 * σ.unit ν := rfl
  have room : 6 * (ν.sqrt + 1) * c + (l + 1) ≤ σ.unit ν :=
    le_trans (by linarith [Nat.zero_le (l * ν.sqrt), Nat.zero_le ν.sqrt]) (Nat.mul_le_mul_right (ν.sqrt + 1) large)
  have loss : (colors ν + 2) ^ c ≤ 2 ^ (6 * (ν.sqrt + 1) * c) := by
    have := two_pow_le (show 5 * (ν.sqrt + 1) + 1 ≤ 6 * (ν.sqrt + 1) by omega)
    have := two_pow_le (show 1 ≤ 5 * (ν.sqrt + 1) by omega)
    rw [Nat.pow_mul 2 _ c, colors]
    exact Nat.pow_le_pow_left (by omega) c
  refine ⟨(Nat.mul_one _).trans_le (loss.trans (two_pow_le (by omega))), ?_⟩
  calc _ < 2 ^ l * (2 ^ (6 * (ν.sqrt + 1) * c) * 2 ^ (6 * σ.unit ν + 1)) :=
        Nat.mul_lt_mul_of_lt_of_le Nat.lt_two_pow_self
          (Nat.mul_le_mul loss (Nat.pow_lt_pow_right (by omega) (by omega))) (by positivity)
    _ ≤ _ := by simp only [← Nat.pow_add]; exact two_pow_le (by simp only [m]; omega)

/-! ## What the verifier spends -/

variable (σ ν t)

/-- The verifier spends `N ^ 1.9` on each matrix of a system, and `N²` on each dense one. -/
def cost : ℕ := σ.equations ν t * 2 ^ (σ.κ * t + 19 * ν / 10) + σ.dense ν t * 2 ^ (σ.κ * t + 2 * ν)

/-- It can afford that for every one of the systems. -/
theorem cost_le : ∃ C, ∀ ν, ∀ t ≤ σ.rounds ν, σ.cost ν t ≤ 2 ^ (σ.m ν + 2 * ν) * C := by
  refine ⟨2 ^ (2 * σ.A * (20 * σ.A + 1) + 1) + 1, fun ν t le => ?_⟩
  have := Nat.mul_le_mul_left σ.κ le
  have rounds_eq : σ.rounds ν = 2 * σ.unit ν := rfl
  have few : 10 * σ.rounds ν ≤ ν + 10 * (2 * σ.A * (20 * σ.A + 1)) := by
    have := ν.sqrt_le
    simp only [rounds, unit]
    rcases le_total ν.sqrt (20 * σ.A) with h | h
    · linarith [Nat.mul_le_mul_left σ.A h, Nat.zero_le ν]
    · linarith [Nat.mul_le_mul_left ν.sqrt h, Nat.zero_le (σ.A * σ.A)]
  rw [Nat.mul_succ, cost, equations, dense]
  simp only [← Nat.pow_add]
  apply Nat.add_le_add <;> exact two_pow_le (by simp only [m]; omega)

theorem checkable {Γ : Type} [Context Γ] {P : Γ → Prop} (t : Γ → ℕ) (le : ∀ γ, t γ ≤ σ.rounds (logOrder γ))
    (h : Checks .polylog (fun γ => σ.cost (logOrder γ) (t γ)) P) :
    Checkable (fun γ => σ.m (logOrder γ) + 2 * logOrder γ) P :=
  h.mono <| σ.cost_le.imp fun _ bound γ => (bound _ _ (le γ)).trans
    (Nat.mul_le_mul (Nat.le_succ _) (Nat.lt_pow_self (Nat.le_add_left 2 _)).le)

end Rounds

end RigidMatrices
