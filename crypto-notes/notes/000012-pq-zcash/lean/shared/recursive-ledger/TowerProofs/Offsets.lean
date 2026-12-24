import TowerProofs.IopToolkit
open Finset
namespace TowerProofs
def off (t g : ℕ) : ℕ := t / 2 ^ (g + 1) * 2 ^ (g + 1)
theorem off_ok : ∀ t < 2048, ((List.range 11).reverse.map fun g => if t.testBit g then 2 ^ g else 0).sum = t ∧ (∑ g : Fin 11, if t.testBit g then 2 ^ g.1 else 0) = t ∧
    ∀ g < 11, t.testBit g → off t g + 2 ^ g ≤ t ∧ ∀ h < g, off t g + 2 ^ g ≤ off t h := fun t h => by
  have e : ∀ g, (if t.testBit g then 2 ^ g else 0) = t / 2 ^ g % 2 * 2 ^ g := fun g => by
    rw [Nat.testBit_eq_decide_div_mod_eq]; rcases Nat.mod_two_eq_zero_or_one (t / 2 ^ g) with x | x <;> simp [x]
  simp only [e]
  have s : ∀ n, ∑ g ∈ range n, t / 2 ^ g % 2 * 2 ^ g = t % 2 ^ n := fun n => by
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih => rw [sum_range_succ, ih, Nat.mod_pow_succ, mul_comm]
  have s := (s 11).trans (Nat.mod_eq_of_lt h)
  refine ⟨by rw [List.map_reverse, List.sum_reverse]; exact s, (Fin.sum_univ_eq_sum_range (fun g => t / 2 ^ g % 2 * 2 ^ g) 11).trans s, fun g l b => ?_⟩
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at b
  unfold off
  refine ⟨by interval_cases g <;> omega, fun k m => by interval_cases g <;> interval_cases k <;> omega⟩
end TowerProofs
