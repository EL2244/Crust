import QuantumOracleQueries.Sanity.Circuits
import QuantumOracleQueries.Simulation.Trees
import QuantumOracleQueries.Statements.PartII

/-!
# Tests of the definitions in Section 9

The distinguishers include all decision trees, and the bound on the number of fixed positions matters: one bit of advice about
`P + 1` positions cannot be presampled with `P` of them.
-/

noncomputable section
namespace QuantumOracleQueries
open Function Shared.Quantum
open Cryptography (QueryAlg)

/-- A decision tree is a quantum algorithm with as many queries. -/
theorem exists_quantum_of_tree {X Y Out : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    [AddCommGroup Y] {g : QueryAlg X Y Out} {T : ℕ} (depth : g.AtMost T) :
    ∃ A : QuantumQueryAlgorithm X Y Out, A.queries ≤ T ∧ ∀ H, A.run H = .pure (g.run H) := by
  obtain ⟨B, queries, run⟩ := exists_algorithm_of_tree depth Law.pure
  obtain ⟨A, few, same⟩ := B.exists_quantum
  exact ⟨A, few.trans_eq queries, fun H => same ▸ run H⟩

/-- If a position is left free, then the sum of all the values is uniform. -/
theorem fake_map_sum {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [AddCommGroup Y] {ρ : List (X × Y)}
    (short : ρ.length < Fintype.card X) : (fake ρ).map (∑ i, · i) = unif Y := by
  obtain ⟨i, -, free⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := dom ρ) (t := Finset.univ)
    ((card_dom_le ρ).trans_lt short)
  have sum (G : X → Y) (y : Y) : ∑ j, reprogram ρ (update G i y) j = y + ∑ j ∈ Finset.univ \ {i}, reprogram ρ G j := by
    rw [← Finset.sum_update_of_mem (Finset.mem_univ i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ dom ρ
    · rw [update_of_ne fun e : j = i => free (e ▸ hj), reprogram_of_mem hj]
    · rw [reprogram_of_notMem hj]
      obtain rfl | ne := eq_or_ne j i
      · simp
      · rw [update_of_ne ne, update_of_ne ne, reprogram_of_notMem hj]
  refine Law.ext' fun φ => ?_
  rw [Law.ex_map, ex_fake, unif_fun, Law.ex_pi_update _ i]
  refine (Law.ex_congr _ fun G => ?_).trans (Law.ex_const _ _)
  simp only [sum, ex_unif]
  exact congrArg (· / _) (Equiv.sum_comp (Equiv.addRight _) φ)

/-- **If the advice is the parity of `P + 1` bits, then `P + 1` queries have advantage one half** against any mixture of
`P`-bit-fixing sources. -/
theorem parity_cannot_be_presampled {P : ℕ} {advantage : ℕ → ℝ}
    (h : CanBePresampled (fun (H : Fin (P + 1) → Fin 2) (_ : Fin 1) => decide (∑ i, H i = 0)) P advantage) :
    1 / 2 ≤ advantage (P + 1) := by
  obtain ⟨source, mixture, close⟩ := h
  let add (l : List (Fin (P + 1))) : QueryAlg (Fin (P + 1)) (Fin 2) (Fin 2) :=
    l.foldr (fun i rest => .ask i fun y => rest.map (y + ·)) (.ret 0)
  have adds (l : List (Fin (P + 1))) : (add l).AtMost l.length ∧ ∀ H, (add l).run H = (l.map H).sum := by
    induction l with
    | nil => exact ⟨trivial, fun _ => rfl⟩
    | cons i l ih => exact ⟨fun _ => ih.1.map _, fun H => (QueryAlg.run_map ..).trans (congrArg (H i + ·) (ih.2 H))⟩
  choose A few run using fun z : BitString 1 =>
    exists_quantum_of_tree ((adds (List.finRange _)).1.map fun s => decide (decide (s = 0) = z 0))
  simp only [QueryAlg.run_map, (adds _).2, ← Fin.sum_univ_def, List.length_finRange] at few run
  have guess (z : BitString 1) : ((source z).bind (A z).run).mass true = 1 / 2 := by
    obtain ⟨fixed, short, same⟩ := mixture z
    rw [same, Law.mass_bind, Law.ex_bind]
    refine (Law.ex_congr_support _ fun ρ hρ => ?_).trans (Law.ex_const _ _)
    have uniform := congrArg (·.ex fun s => if decide (s = 0) = z 0 then 1 else 0)
      (fake_map_sum (ρ := ρ) (by simpa using Nat.lt_succ_of_le (short ρ hρ)))
    simp only [run, Law.mass_pure, decide_eq_true_eq]
    refine uniform.trans ?_
    cases z 0 <;> simp [ex_unif]
  have apart := close (P + 1) A few
  simp only [Law.mass_bind (unif _), guess, run, Law.mass_pure, decide_true, ite_true, Law.ex_const] at apart
  exact apart.trans' (by norm_num)

end QuantumOracleQueries
