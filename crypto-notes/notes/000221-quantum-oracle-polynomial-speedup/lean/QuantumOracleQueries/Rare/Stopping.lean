import Shared.Probability.MarkovChain

/-!
# A Markov chain cannot stay busy for long

Suppose that each step from a busy state can be expected to use up a fixed share of a budget. By Markov's inequality, the
chain soon leaves the busy states with probability at least 1/2. This is so from any state, so the chance of staying busy for
`k` times as long is at most `2⁻ᵏ`.
-/

noncomputable section
namespace QuantumOracleQueries

variable {State : Type} (step : State → Law State) (busy : State → Prop)

open Classical in
/-- The probability that the chain, started in a given state, is busy in each of its first `j` states. -/
def staysBusy : ℕ → State → ℝ
  | 0, _ => 1
  | j + 1, s => if busy s then (step s).ex (staysBusy j) else 0

variable {step busy}

theorem staysBusy_le_one : ∀ j s, staysBusy step busy j s ≤ 1
  | 0, _ => le_rfl
  | j + 1, s => by rw [staysBusy]; split_ifs; exacts [Law.ex_le_const _ (staysBusy_le_one j), zero_le_one]

/-- Markov's inequality for the number of busy steps, if each costs `δ` on average. -/
theorem staysBusy_le_budget {budget : State → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (nonneg : ∀ s, 0 ≤ budget s)
    (costs : ∀ s, busy s → (step s).ex budget ≤ budget s - δ) (j : ℕ) (s : State) :
    j * δ * staysBusy step busy j s ≤ budget s := by
  induction j generalizing s with
  | zero => simpa using nonneg s
  | succ j ih =>
    rw [staysBusy]
    split_ifs with hs
    · have first := mul_le_of_le_one_right hδ (Law.ex_le_const (step s) (staysBusy_le_one (step := step) (busy := busy) j))
      have later := (Law.ex_const_mul ..).ge.trans (Law.ex_mono (step s) ih)
      push_cast
      linarith [costs s hs]
    · simpa using nonneg s

/-- A bound that holds from every state can be applied again at any later stage. -/
theorem staysBusy_add_le {r : ℕ} {p : ℝ} (h : ∀ s, staysBusy step busy r s ≤ p) (j : ℕ) (s : State) :
    staysBusy step busy (r + j) s ≤ p * staysBusy step busy j s := by
  induction j generalizing s with
  | zero => simpa [staysBusy] using h s
  | succ j ih =>
    rw [← add_assoc, staysBusy, staysBusy]
    split_ifs
    exacts [(Law.ex_mono _ ih).trans_eq (Law.ex_const_mul ..), (mul_zero p).ge]

/-- So a chance of one half becomes a chance of `2⁻ᵏ`. -/
theorem staysBusy_mul_le {r : ℕ} (h : ∀ s, staysBusy step busy r s ≤ 1 / 2) (k : ℕ) (s : State) :
    staysBusy step busy (k * r) s ≤ 1 / 2 ^ k := by
  induction k with
  | zero => simpa using staysBusy_le_one 0 s
  | succ k ih =>
    rw [Nat.succ_mul, add_comm, pow_succ, ← div_div]
    linarith [staysBusy_add_le h (k * r) s]

/-- If a loss stays small on average from any state that is not busy, then it is small unless the chain stays busy. -/
theorem ex_steps_le_add_staysBusy {loss : State → ℝ} {b : ℝ} (hb : 0 ≤ b) (le_one : ∀ s, loss s ≤ 1)
    (settled : ∀ s, ¬busy s → ∀ j, ((Law.pure s).steps step j).ex loss ≤ b) (j : ℕ) (s : State) :
    ((Law.pure s).steps step j).ex loss ≤ b + staysBusy step busy j s := by
  induction j generalizing s with
  | zero => exact (le_one s).trans (le_add_of_nonneg_left hb)
  | succ j ih =>
    rw [staysBusy]
    split_ifs with hs
    · rw [Law.steps_succ', Law.pure_bind, Law.steps_eq_bind, Law.ex_bind]
      exact (Law.ex_mono _ ih).trans_eq (by rw [Law.ex_add, Law.ex_const])
    · simpa using settled s hs (j + 1)

end QuantumOracleQueries
