import Shared.Quantum.Definitions.Queries
import Shared.Complexity.PolyTime
import Shared.Cryptography.Asymptotics
import Shared.Cryptography.Efficient

/-! # Experiments that look alike

An experiment assigns to each value of the security parameter, and to each distinguisher, her probability of accepting.
Looking alike is transitive, and it is preserved by reductions that take polynomially many queries. -/

noncomputable section
namespace QuantumIdealCipher
open Shared Shared.Quantum Complexity Cryptography Filter
variable {Q R : ℕ → Type} [∀ n, Fintype (Q n)] [∀ n, DecidableEq (Q n)] [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)]

/-- The two probabilities of accepting differ negligibly, for every polynomial number of queries. -/
def LookAlike (p p' : ∀ n, QueryAlgorithm (Q n) Bool → ℝ) : Prop :=
  ∀ q, PolyBounded q → ∃ ε, Negligible ε ∧ ∀ᶠ n in atTop, ∀ D, D.queries ≤ q n → |p n D - p' n D| ≤ ε n

namespace LookAlike
variable {p p' p'' : ∀ n, QueryAlgorithm (Q n) Bool → ℝ}

theorem of_eq (same : ∀ᶠ n in atTop, ∀ D, p n D = p' n D) : LookAlike p p' :=
  fun _ _ => ⟨_, .zero, same.mono fun n same D _ => by simp [same]⟩

theorem trans (h : LookAlike p p') (h' : LookAlike p' p'') : LookAlike p p'' := by
  intro q poly
  obtain ⟨ε, small, close⟩ := h q poly
  obtain ⟨ε', small', close'⟩ := h' q poly
  refine ⟨_, small.add small', ?_⟩
  filter_upwards [close, close'] with n close close' D few
  exact (abs_sub_le ..).trans (add_le_add (close D few) (close' D few))

/-- A reduction turns each distinguisher for `r` and `r'` into one for `p` and `p'`. Her new number of queries is
computed, in unary, in polynomial time. -/
theorem reduce {r r' : ∀ n, QueryAlgorithm (R n) Bool → ℝ} (h : LookAlike p p') (queries : ℕ → ℕ → ℕ)
    (efficient : PolyTime fun a : ℕ × ℕ => queries a.1 a.2)
    (reduces : ∀ n D, ∃ D', D'.queries = queries n D.queries ∧ p n D' = r n D ∧ p' n D' = r' n D) : LookAlike r r' := by
  rintro q ⟨c, poly⟩
  have bound : PolyTime fun n => ∑ i ∈ Finset.range (n ^ c + c + 1), queries n i := by polytime
  obtain ⟨ε, small, close⟩ := h _ (polyBounded_of_pbound bound.ptime.pbound)
  refine ⟨ε, small, close.mono fun n close D few => ?_⟩
  obtain ⟨D', count, same, same'⟩ := reduces n D
  rw [← same, ← same']
  refine close D' (count.trans_le (Finset.single_le_sum (f := queries n) (fun _ _ => Nat.zero_le _) ?_))
  exact Finset.mem_range.2 (Nat.lt_succ_of_le (few.trans (poly n)))

/-- In particular, each sequence of distinguishers has a negligible advantage. -/
theorem negligible (h : LookAlike p p') (D : ∀ n, QueryAlgorithm (Q n) Bool)
    (poly : PolyBounded fun n => (D n).queries) : Negligible fun n => p n (D n) - p' n (D n) := by
  obtain ⟨ε, small, close⟩ := h _ poly
  exact small.of_le (close.mono fun n close => close (D n) le_rfl)

/-- For probabilities, the bound can be made to hold for small `n` too. -/
theorem exists_bound (h : LookAlike p p') (mem : ∀ n D, p n D ∈ Set.Icc 0 1) (mem' : ∀ n D, p' n D ∈ Set.Icc 0 1)
    {q : ℕ → ℕ} (poly : PolyBounded q) : ∃ ε, Negligible ε ∧ ∀ n D, D.queries ≤ q n → |p n D - p' n D| ≤ ε n := by
  obtain ⟨ε, small, close⟩ := h q poly
  obtain ⟨n₀, close⟩ := eventually_atTop.1 close
  refine ⟨fun n => if n₀ ≤ n then ε n else 1, ?_, fun n D few => ?_⟩
  · exact small.congr' ((eventually_ge_atTop n₀).mono fun n large => (ite_eq_left large).symm)
  · dsimp only
    split_ifs with large
    exacts [close n large D few, Real.dist_le_of_mem_Icc_01 (mem n D) (mem' n D)]

end LookAlike
end QuantumIdealCipher
