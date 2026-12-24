import CircuitMinimization.Learning.Lottery
import Shared.Complexity.Circuit.Majority
import Shared.Complexity.Circuit.Numbers

/-! # Drawing a point in proportion to its weight

A point with e mistakes has the weight 2^e, and enters 2^e tickets in a lottery. Each mistake adds one lot of tickets. -/

noncomputable section
namespace CircuitMinimization
open Complexity Finset

/-- The weight of a point, from the record of the rounds in which it was mispredicted. -/
def weight {k : ℕ} (mistakes : Fin k → F2) : ℕ := 2 ^ #{i | mistakes i = 1}

/-- Count the mistakes in binary, and compare the count with j. -/
theorem hasCirc_le_mistakes {j k : ℕ} (le : j ≤ k) :
    HasCirc (fun mistakes : Fin k → F2 => if j ≤ #{i | mistakes i = 1} then (1 : F2) else 0) ((k + 2) ^ 3) := by
  have count := hasCirc_bin_card (s := 0) univ (f := fun i (m : Fin k → F2) => m i) (fun i _ => (IsProj.apply i).hasCirc) k
  have compare := ((hasCirc_num_lt k).comp (count.prodMk ((IsProj.const (bin k j)).hasCirc (s := 0)))).not
  have fits {a : ℕ} (h : a ≤ k) : num (bin k a) = a := num_bin (h.trans_lt Nat.lt_two_pow_self)
  refine hasCirc_decide.1 ((compare.congr fun m => ?_).mono ?_)
  · simp only [fits le, fits ((card_le_univ _).trans (Fintype.card_fin k).le), ← decide_not, not_lt]
  · rw [card_univ, Fintype.card_fin]
    nlinarith

/-- A random circuit that reads the mistakes of k rounds, draws a point in proportion to its weight, and looks up its example. -/
structure Sampler (X : Type) [Fintype X] (k : ℕ) : Type 1 where
  Ω : Type
  coins : Law Ω
  pick : Ω → (X → Fin k → F2) → X
  proportional : ∀ m (φ : X → ℝ), (∑ x, (weight (m x) : ℝ)) * coins.ex (fun ω => φ (pick ω m)) = ∑ x, weight (m x) * φ x
  circuit : ∀ ω (β : Type) [Bits β] [Zero β], HasCirc (fun p : (X → Fin k → F2) × (X → β) => p.2 (pick ω p.1))
    (Fintype.card X * (k + 1) * ((k + 2) ^ 3 + 3 * len β))

theorem nonempty_sampler (X : Type) [Fintype X] [Nonempty X] (k : ℕ) : Nonempty (Sampler X k) := by
  have light (e : Fin k → F2) : weight e ≤ 2 ^ k := Nat.pow_le_pow_right two_pos ((card_le_univ _).trans (Fintype.card_fin k).le)
  let entered (m : X → Fin k → F2) : Finset (X × Fin (2 ^ k)) := univ.filter fun t => t.2.val < weight (m t.1)
  have tally (m) (φ : X → ℝ) : ∑ t ∈ entered m, φ t.1 = ∑ x, weight (m x) * φ x := by
    rw [sum_filter, Fintype.sum_prod_type]
    simp only [← sum_filter, sum_const, Fin.card_filter_val_lt, min_eq_right (light _), nsmul_eq_mul]
  choose winner wins using fun (ρ : Ranking (X × Fin (2 ^ k))) m => exists_wins ρ (S := entered m)
    ⟨(Classical.arbitrary X, ⟨0, Nat.two_pow_pos k⟩), mem_filter.2 ⟨mem_univ _, Nat.two_pow_pos _⟩⟩
  refine ⟨_, unif _, fun ρ m => (winner ρ m).1, fun m φ => ?_, fun ρ β _ _ => ?_⟩
  · have count := tally m fun _ => 1
    simp only [sum_const, nsmul_eq_mul, mul_one] at count
    rw [← count, ← tally]
    exact winner_is_uniform (fun ρ => wins ρ m) fun t => φ t.1
  · -- Ticket number j of a point is entered from ⌈log (j + 1)⌉ mistakes on.
    obtain ⟨ψ, circuit, correct⟩ := exists_prize_circuit (α := (X → Fin k → F2) × (X → β)) (Lot := X × Fin (k + 1)) ρ
      (fun t => (t.1, ⟨Nat.clog 2 (t.2 + 1), Nat.lt_succ_of_le (Nat.clog_le_of_le_pow t.2.2)⟩))
      (fun l => (hasCirc_le_mistakes l.2.is_le).comp_proj ((IsProj.apply l.1).comp IsProj.id.fst))
      (prize := fun l p => p.2 l.1) (fun l => by fun_prop) (Fintype.card X * (k + 1)) univ (by simp)
    refine circuit.congr fun p => (correct p _ _ (fun t => ?_) (wins ρ p.1)).symm
    exact mem_filter.trans (by simp [weight, Nat.clog_le_iff_le_pow])

end CircuitMinimization
