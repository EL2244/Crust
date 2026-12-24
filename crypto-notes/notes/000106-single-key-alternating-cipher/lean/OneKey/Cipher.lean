import OneKey.Words
import OneKey.Game.HCoefficient

/-!
# The cipher as a cycle

Between the rounds we allow any keyed permutations in place of key additions. The real world is the one in which going once
around the cycle `P₁, …, Pᵣ, E⁻¹` is the identity.
-/

namespace OneKey
open Equiv Finset

variable {K X : Type} {r : ℕ}

/-- The cipher `φᵣ ∘ Pᵣ ∘ ⋯ ∘ φ₁ ∘ P₁ ∘ φ₀`. -/
def sequential : {r : ℕ} → (Fin (r + 1) → Perm X) → (Fin r → Perm X) → Perm X
  | 0, φ, _ => φ 0
  | r + 1, φ, P => φ (Fin.last (r + 1)) * P (Fin.last r) * sequential (Fin.init φ) (Fin.init P)

theorem keyAlternating_eq_sequential {n : ℕ} (k : Fin (r + 1) → Block n) :
    keyAlternating k = sequential fun i => Equiv.addLeft (k i) := by
  induction r with
  | zero => rfl
  | succ r ih => exact funext fun P => by rw [keyAlternating, sequential, ih]; rfl

/-- The word `P₁ φ₁ P₂ φ₂ ⋯ Pᵣ φᵣ E⁻¹ φ₀ P₁ ⋯`, of period `r + 1`. The cipher stands at position `r`. -/
def cycle (φ : K → Fin (r + 1) → Perm X) : Word (Option (Fin r)) K X where
  letter t := if h : t % (r + 1) < r then (some ⟨_, h⟩, true) else (none, false)
  link t k := φ k ⟨(t + 1) % (r + 1), Nat.mod_lt _ r.succ_pos⟩

variable (φ : K → Fin (r + 1) → Perm X)

theorem cycle_letter_round (i : Fin r) : (cycle φ).letter i = (some i, true) := by
  simp [cycle, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt i.2)]

theorem cycle_letter_cipher : (cycle φ).letter r = (none, false) := by simp [cycle]

theorem budgets_cycle {qe qp : ℕ} (t : ℕ) :
    budgets qe qp ((cycle φ).letter t).1 = if t % (r + 1) < r then qp else qe := by
  simp only [cycle]
  split_ifs <;> rfl

/-- Wherever it starts, one turn passes the cipher once and each round once. -/
theorem prod_budgets_cycle {qe qp : ℕ} (a : ℕ) :
    ∏ t ∈ Ico a (a + (r + 1)), budgets qe qp ((cycle φ).letter t).1 = qe * qp ^ r := by
  simp only [budgets_cycle]
  induction a with
  | zero =>
    rw [zero_add, ← range_eq_Ico, prod_range_succ, ite_eq_right (by simp), prod_congr rfl fun t ht =>
      ite_eq_left ((Nat.mod_le _ _).trans_lt (mem_range.1 ht)), prod_const, card_range, mul_comm]
  | succ a ih =>
    rw [← ih, Nat.add_right_comm, prod_Ico_succ_top (by omega), prod_eq_prod_Ico_succ_bot (a := a) (by omega),
      Nat.add_mod_right, mul_comm]

variable [DecidableEq X] (h : History (Option (Fin r)) X) (k : K)

theorem cycle_edges_round (i : Fin r) : (cycle φ).edges h k i = linked (table h (some i, true)) (φ k i.succ) := by
  rw [Word.edges, cycle_letter_round]
  exact congrArg (fun j => linked _ (φ k j)) (Fin.ext (Nat.mod_eq_of_lt i.succ.2))

theorem cycle_edges_cipher : (cycle φ).edges h k r = linked (table h (none, false)) (φ k 0) := by
  rw [Word.edges, cycle_letter_cipher]
  exact congrArg (fun j => linked _ (φ k j)) (Fin.ext (Nat.mod_self _))

theorem cycle_edges_periodic (t : ℕ) : (cycle φ).edges h k (t + (r + 1)) = (cycle φ).edges h k t := by
  simp only [Word.edges, cycle, Nat.add_right_comm t (r + 1) 1, Nat.add_mod_right]

end OneKey
