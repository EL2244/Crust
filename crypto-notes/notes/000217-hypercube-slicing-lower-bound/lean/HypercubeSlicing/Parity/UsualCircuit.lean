import HypercubeSlicing.Statements
import HypercubeSlicing.Parity.Threshold
import Shared.Complexity.Boolean.Basic

/-!
# The usual circuit for parity (Section 4)

The first layer tests whether `x₁ + … + xₙ ≥ j` for `j = 1, …, n`, and the output gate takes the alternating sum of the
answers.
-/

noncomputable section

namespace HypercubeSlicing

open Finset Complexity Hyperplane

variable {n : ℕ}

/-- The hyperplanes of the gates: `n` in the first layer, and then the output gate. -/
def usualGate (j : Fin (n + 1)) : Hyperplane (Fin n) :=
  if j.val < n then layer (j.val + 1) else ⟨fun a => (-1) ^ a.val, 1⟩

abbrev usualCircuit (n : ℕ) : Circuit (Fin n) Unit where
  size := n + 1
  gate j := ⟨n, fun y => 0 ≤ (usualGate j).eval y⟩
  arg j a := if j.val < n then .input a else .gate a.castSucc
  out _ := .gate (Fin.last n)
  acyclic j a i reads := by
    split_ifs at reads with first
    cases reads
    exact a.2.trans_le (not_lt.1 first)

theorem value_usualCircuit (x : Vertex (Fin n)) (a : Fin n) :
    (usualCircuit n).value x a.castSucc = decide (a.val < hammingNorm x) := by
  rw [Circuit.value_eq]
  simp only [usualGate, Fin.val_castSucc, a.2, ite_true, Circuit.wire, Source.value, eval_layer, sub_nonneg,
    decide_eq_decide]
  exact mod_cast Nat.add_one_le_iff

theorem alternating_sum {s : ℕ} (le : s ≤ n) :
    (∑ a : Fin n, if a.val < s then (-1 : ℝ) ^ a.val else 0) = if Even s then 0 else 1 := by
  rw [← neg_one_geom_sum, Fin.sum_univ_eq_sum_range fun a => if a < s then (-1 : ℝ) ^ a else 0, ← sum_filter]
  congr 1
  ext a
  simp only [mem_filter, mem_range]
  omega

theorem eval_usualCircuit (x : Vertex (Fin n)) : (usualCircuit n).eval x () = parityOf x := by
  change (usualCircuit n).value x (Fin.last n) = _
  rw [Circuit.value_eq]
  simp only [usualGate, Fin.val_last, lt_irrefl, ite_false, Circuit.wire, Source.value, value_usualCircuit, eval,
    decide_eq_true_eq, alternating_sum ((hammingNorm_le_card_fintype (x := x)).trans_eq (Fintype.card_fin n)),
    parityOf_eq, decide_eq_decide, ← Nat.not_even_iff_odd]
  split_ifs with even <;> simp [even]

theorem usual_parity_circuit : UsualParityCircuit := by
  refine fun n => ⟨usualCircuit n, ⟨fun j => ⟨usualGate j, fun _ => decide_eq_true_iff⟩, ?_, eval_usualCircuit⟩, rfl, ?_⟩
  · refine ⟨fun j => if j.val < n then 0 else 1, fun j a i reads => ?_⟩
    dsimp only at reads
    split_ifs at reads with first
    cases reads
    simp only [Fin.val_castSucc, a.2, first, ite_true, ite_false]
    decide
  · simp only [Circuit.wires_eq_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    ring

end HypercubeSlicing
