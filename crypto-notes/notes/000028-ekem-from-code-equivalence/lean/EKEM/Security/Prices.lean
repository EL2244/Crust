import EKEM.Statements
import EKEM.Machine.Probability

/-! # What a bound on an attacker's steps says about its queries -/

noncomputable section
namespace EKEM
open Shared.Quantum

variable {Query : Type} {A : Program Query} {price price' : Operation → ℕ} {T : ℕ}

/-- At prices that are `k` times lower, the cost is `k` times lower. -/
theorem Program.CostsAtMost.scale (h : A.CostsAtMost price T) (k : ℕ) (pos : 0 < k)
    (le : ∀ l, price' (A.instr l).operation * k ≤ price (A.instr l).operation) : A.CostsAtMost price' (T / k) := by
  obtain ⟨t, total, halts⟩ := h
  have add {a b c : ℕ} (h : a * k ≤ b) : a + c / k ≤ (b + c) / k :=
    (Nat.le_div_iff_mul_le pos).2 (Nat.add_mul a _ k ▸ Nat.add_le_add h (Nat.div_mul_le_self c k))
  refine ⟨t / k, (add ((Finset.sum_mul ..).trans_le (Finset.sum_le_sum fun l _ => le l))).trans
    (Nat.div_le_div_right total), fun input => ?_⟩
  suffices ∀ l M t, A.HaltsWithin price input l M t → A.HaltsWithin price' input l M (t / k) from this _ _ _
    (halts input)
  intro l M t h
  induction h with
  | halt => exact .halt
  | step _ ih => exact (HaltsWithin.step ih).mono (add (le _))

theorem HashedKEM.advantage_le_one (E : HashedKEM) (A : Program EKEM.Query) (U : ℕ) : E.advantage A U ≤ 1 := by
  have low (b) : 0 ≤ E.acceptance A U b :=
    Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => by split; exacts [le_rfl, A.probIn_nonneg]
  have high (b) : E.acceptance A U b ≤ 1 :=
    Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => by split; exacts [zero_le_one, A.probIn_le_one]
  exact abs_le.2 ⟨by linarith [low true, high false], by linarith [low false, high true]⟩

/-- An attacker that cannot afford a query has no advantage. -/
theorem advantage_eq_zero (E : HashedKEM) {A : Program EKEM.Query} (h : A.CostsAtMost attackerSteps T)
    (few : T < 2 ^ 10)
    (U : ℕ) : E.advantage A U = 0 := by
  obtain ⟨t, total, -⟩ := h
  have cheap (l) : attackerSteps (A.instr l).operation < 2 ^ 10 :=
    (Finset.single_le_sum (f := fun l => attackerSteps (A.instr l).operation) (by simp)
      (Finset.mem_univ l)).trans_lt (by omega)
  have same {State} (game game' : Game _ State) (H input accept) (t : ℕ) :
      A.probFrom H game input accept t = A.probFrom H game' input accept t := by
    induction t with
    | zero => funext l M s ψ; cases l <;> rfl
    | succ t ih =>
      funext l M s ψ
      rcases l with _ | l
      · rfl
      have := cheap l
      simp only [Program.probFrom, ih]
      cases eq : A.instr l <;> first | rfl | exact absurd (eq ▸ this) (lt_irrefl _)
  simp only [HashedKEM.advantage, HashedKEM.acceptance, Program.probIn,
    fun H keys => same (E.game H keys true) (E.game H keys false), sub_self, abs_zero]

/-! ## Classical programs

A program without qubits could still contain a query in superposition on no qubits at all. It does nothing, and we
replace it by an empty classical query. -/

def Instr.classical {Line Array Qubit : Type} (a : Array) : Instr Query Line Array Qubit → Instr Query Line Array Qubit
  | .superposedHash .. => .hash ⟨a, 0, 0⟩ ⟨a, 0, 0⟩
  | i => i

abbrev Program.classical (A : Program Query) : Program Query :=
  { A with instr := fun l => (A.instr l).classical A.output }

theorem Program.after_classical (l M) : A.classical.after l M = A.after l M := by
  simp only [after]
  cases A.instr l <;> rfl

theorem Instr.effect_classical {Line Array Qubit : Type} (a : Array) (i : Instr Query Line Array Qubit) (input y M) :
    (i.classical a).effect input y M = i.effect input y M := by
  cases i <;> first | rfl | exact funext fun _ => ite_eq_right (by simp)

theorem exists_classical (E : HashedKEM) {A : Program EKEM.Query} (hA : A.IsClassical) (fits : A.QueriesFit maxQuery)
    (cost : A.CostsAtMost attackerSteps T) : ∃ B : Program EKEM.Query, B.IsClassical ∧ B.QueriesFit maxQuery ∧
      B.CostsAtMost attackerSteps T ∧ B.CostsAtMost superposedQueries 0 ∧ E.advantage B = E.advantage A := by
  have price (l) : attackerSteps ((A.instr l).classical A.output).operation = attackerSteps (A.instr l).operation := by
    cases A.instr l <;> rfl
  have cost' : A.classical.CostsAtMost attackerSteps T := by
    obtain ⟨t, total, halts⟩ := cost
    refine ⟨t, by simpa only [price] using total, fun input => ?_⟩
    suffices ∀ l M t, A.HaltsWithin attackerSteps input l M t → A.classical.HaltsWithin attackerSteps input l M t from
      this _ _ _ (halts input)
    intro l M t h
    induction h with
    | halt => exact .halt
    | step _ ih =>
      rw [← price]
      exact .step (A := A.classical) (by simpa only [Program.after_classical, Instr.effect_classical] using ih)
  have same {State} (H) (game : Game _ State) (input accept) (t : ℕ) :
      A.classical.probFrom H game input accept t = A.probFrom H game input accept t := by
    induction t with
    | zero => funext l M s ψ; cases l <;> rfl
    | succ t ih =>
      funext l M s ψ
      rcases l with _ | l
      · rfl
      simp only [Program.probFrom, ih, Program.after_classical, Instr.effect_classical]
      cases A.instr l with
      | superposedHash a b wires =>
        have : IsEmpty A.Qubit := hA
        have : IsEmpty (Fin a ⊕ Fin b) := Function.isEmpty wires
        have trivial : onWires wires (xorOracle fun x j => H (.ofFn x) j) = 1 := by
          ext x y; simp [onWires, xorOracle, basisMap, Matrix.one_apply, eq_iff_true_of_subsingleton]
        simp only [Instr.classical, Instr.effect, trivial, Matrix.one_mulVec]
      | _ => rfl
  refine ⟨A.classical, hA, fun l s a b => ?_, cost', ?_, funext fun U => ?_⟩
  · have := fits l s a b
    dsimp only
    generalize A.instr l = i at this
    cases i with
    | superposedHash => rintro ⟨⟩; simp
    | _ => exact this
  · refine Nat.div_eq_of_lt T.lt_add_one ▸ cost'.scale (T + 1) T.succ_pos fun l => ?_
    dsimp only
    cases A.instr l <;> simp [Instr.classical, Instr.operation, superposedQueries]
  · simp only [HashedKEM.advantage, HashedKEM.acceptance, Program.probIn, same]

end EKEM
