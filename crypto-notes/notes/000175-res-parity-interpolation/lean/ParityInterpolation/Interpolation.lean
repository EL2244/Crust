import ParityInterpolation.SmallStrategies
import ParityInterpolation.Refutations.Renumbering

/-!
# Theorem 1.1

Run the machine of Theorem 1.2 on the game of the refutation, with `s = 3 S`. An honest player has a winning strategy of that
size, so the player who is named has no solution.
-/

noncomputable section

namespace ParityInterpolation

open Complexity ProofSystems

abbrev ValidDispute := {D : Dispute // D.Valid}

/-- The names of the positions have polynomial length. -/
theorem smallIf_isPosition {α : Type} {e : α → Tree} {D : α → Dispute} (hD : PTime e D) :
    SmallIf e fun a p => (D a).IsPosition p := by
  have place : SmallIf e fun a k => k ≤ (D a).lines.length := .le (by polytime)
  have value : SmallIf e fun a (w : List Bool) => w.length ≤ ((D a).lines.map List.length).sum :=
    .length_le (by polytime) (.const Bool)
  have answer : SmallIf e fun _ (_ : Option Bool) => True := .of_bounded (.const _)
  refine (place.prod (value.prod answer)).mono fun a p hp => ⟨hp.lt.le, ?_, trivial⟩
  obtain ⟨y, -, eq⟩ := hp.possible true
  rw [← eq, List.length_map]
  exact List.le_sum_of_mem (List.mem_map_of_mem (by simp [Dispute.line, hp.lt]))

/-- Tripling `S` changes only the constant. -/
theorem pbound_quasipoly_three_mul {α : Type} {e : α → Tree} {S ℓ : α → ℕ} (hS : PBound e fun a => 2 ^ (S a).log2 ^ 8)
    (hℓ : PBound e ℓ) (c : ℕ) : PBound e fun a => quasipoly c (3 * S a) (ℓ a) := by
  have le (S : ℕ) : (3 * S).log2 ≤ levels S := by
    obtain rfl | pos := S.eq_zero_or_pos
    · decide
    have := S.lt_log2_self
    exact Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).2 (by rw [levels, pow_succ, pow_succ]; omega))
  simp only [quasipoly_eq]
  exact (((pbound_levels hS).two_pow_of_le fun a => Nat.pow_le_pow_left (le (S a)) 8).mul (hℓ.add (.const 2))).pow c

/-- Interpolation, for axioms that may themselves be linear clauses. -/
theorem exists_liar : ∃ liar : ValidDispute → Bool,
    PolyTimeIn (fun D => 2 ^ D.1.lines.length.log2 ^ 8) liar ∧ ∀ D : ValidDispute, ¬D.1.Honest (liar D) := by
  obtain ⟨M, c, solves⟩ := small_strategies Position
  let e := paddedBy fun D : ValidDispute => 2 ^ D.1.lines.length.log2 ^ 8
  have hD : PTime e (·.1) := PTree.self.fst
  obtain ⟨ℓ, hℓ, names⟩ := smallIf_isPosition hD
  choose liar runs loses using fun D : ValidDispute =>
    solves (3 * D.1.lines.length) (ℓ D) D.2.game fun p hp => (codeLength_eq p).trans_le (names D p (D.2.mem_positions.1 hp))
  refine ⟨liar, (polyTimeIn_pow_iff (.const 2) (by polytime)).2 ?_, fun D ⟨a, ha, solution⟩ => ?_⟩
  · -- The oracle is computed by Gaussian elimination.
    exact ptime_of_outputsWith (e := e) (answer := fun D => D.1.node) runs
      (fun D p a answered => Option.some.inj (Option.ite_none_right_eq_some.1 answered).2) (Dispute.ptime_node hD.weaken .var)
      (by simp only [Dispute.Valid.game]; polytime) (pbound_quasipoly_three_mul (PTime.paddedBy_bound _).pbound hℓ c)
  · -- A player who has a solution has a small winning strategy, and so is not named.
    exact loses D ⟨_, D.2.truthful_wins ha solution, D.2.card_truthful.trans (Nat.mul_le_mul_right _ (by split_ifs <;> decide))⟩

/-- The same for any input from which the dispute can be written down in polynomial time. -/
theorem exists_machine_naming_liar {X : Type} [Coded X] (D : X → Dispute) (hD : PolyTime D) :
    ∃ (M : TuringMachine) (c : ℕ), ∀ t, (D t).Valid →
      ∃ b : Bool, M.Outputs (encode t) (encode b) (quasipoly c (D t).lines.length (codeLength t)) ∧ ¬(D t).Honest b := by
  obtain ⟨liar, fast, lies⟩ := exists_liar
  let Input := {t : X // (D t).Valid}
  let dispute (t : Input) : ValidDispute := ⟨D t.1, t.2⟩
  obtain ⟨M, c, computes⟩ : PolyTimeIn (fun t : Input => 2 ^ (D t.1).lines.length.log2 ^ 8) fun t => liar (dispute t) :=
    (polyTimeIn_pow_iff (.const 2) (by polytime)).2 (fast.ptime (x := dispute) (by polytime) (PTime.paddedBy_bound _).pbound)
  exact ⟨M, c, fun t valid => ⟨_, (computes ⟨t, valid⟩).mono (pow_le_quasipoly ..), lies (dispute ⟨t, valid⟩)⟩⟩

/-- **Theorem 1.1.** -/
theorem interpolation : Interpolation := by
  obtain ⟨M, c, names⟩ := exists_machine_naming_liar (X := CNF ℕ × CNF ℕ × List (LinearClause ℕ) × List Bool)
    (fun t => ⟨t.1.toLinear, t.2.1.toLinear, t.2.2.1, t.2.2.2⟩) (by polytime)
  refine ⟨M, c, fun n A B lines h x => ?_⟩
  obtain ⟨side, outputs, lies⟩ := names (A, B, lines, List.ofFn x)
    ⟨by simpa [mem_variablesOf_toLinear] using h.shared, by simpa only [CNF.toLinear, List.map_append] using h.refutation⟩
  refine ⟨side, outputs, fun ⟨a, ha, solution⟩ => lies ⟨a, fun v hv => ?_, ?_⟩⟩
  · rw [List.length_ofFn] at hv
    simpa [hv] using ha ⟨v, hv⟩
  · cases side <;> exact List.forall_mem_map.2 fun C hC => Clause.holds_toLinear.2 (solution C hC)

end ParityInterpolation
