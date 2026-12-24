import CircuitBounds.Statements
import CircuitBounds.Seeded.Descriptions
import CircuitBounds.UpperBound.CaseAnalysis
/-!
# Trying every circuit

Circuit_s(f) can be refuted by a case analysis. It first splits on the type and the wires of each gate. The circuit is
then known, and is wrong on some input. It then splits on the values of all gates and arguments on that input.
-/
namespace CircuitBounds
open ProofSystems

namespace CaseAnalysis
variable {n s m : ℕ} {f : Input n → Bool}

/-- Suppose that a case fixes the gate `g` and the values on `α`, and falsifies no clause. Then `g` is right on `α`. -/
theorem right_of_no_clause {C : Clause (Var n s)} (K : Circuit n s) (α : Input n) (x : Var n s → Bool) (g : Fin s)
    (typed : (.type g (K.type g), false) ∈ C) (wired : ∀ i, (.wire g i (K.arg g i), false) ∈ C)
    (vals : ∀ a, (.val α a, !x (.val α a)) ∈ C) (args : ∀ i, (.arg α g i, !x (.arg α g i)) ∈ C)
    (none : ∀ A ∈ circuitFormula s f, ¬A ⊆ C) :
    K.CorrectAt α (fun a => x (.val α a)) g ∧ (g.val + 1 = s → x (.val α g) = f α) := by
  have holds {z Ψ} (guard : (z, false) ∈ C) (fixed : ∀ A ∈ Ψ, ∀ l ∈ A, (l.1, !x l.1) ∈ C)
      (sub : whenever z Ψ ⊆ circuitFormula s f) : CNF.Holds Ψ x := fun A mem => by
    by_contra fails
    refine none _ (sub (List.mem_map_of_mem mem)) (List.cons_subset.2 ⟨guard, fun l hl => ?_⟩)
    simpa [Bool.eq_not.2 fun e => fails ⟨l, hl, e⟩] using fixed A mem l hl
  simp only [List.subset_def, circuitFormula, mem_forAll, List.mem_append, List.mem_flatMap] at holds none
  have value (i) := holds_equalsNode.1 <| holds (Ψ := equalsNode (.arg α g i) α (K.arg g i)) (wired i)
    (by cases K.arg g i <;> simp only [equalsNode, List.forall_mem_cons] <;> simp [vals, args])
    fun h => ⟨g, .inr ⟨α, .inl (.inl ⟨i, _, mem_nodesBefore.2 (K.acyclic g i), h⟩)⟩⟩
  have gate := holds_gateClauses.1 <| holds (Ψ := gateClauses (.val α g) (.arg α g 0) (.arg α g 1) (K.type g)) typed
    (by cases K.type g <;> simp only [gateClauses, List.forall_mem_cons] <;> simp [vals, args])
    fun h => ⟨g, .inr ⟨α, .inl (.inr ⟨_, (K.type g).mem_all, h⟩)⟩⟩
  refine ⟨by rwa [value 0, value 1] at gate, fun last => ?_⟩
  by_contra wrong
  exact none [(.val α g, f α)] ⟨g, .inr ⟨α, .inr (by simp [last])⟩⟩ fun mem => by
    simpa [List.mem_singleton.1 mem, Bool.eq_not.2 wrong] using vals g

/-- A case that fixes the circuit is refuted by splitting on the `3s` values on an input where it is wrong. -/
theorem refute_circuit {C : Clause (Var n s)} (hard : ¬(circuitFormula s f).Satisfiable) (le : 3 ≤ m) (K : Circuit n s)
    (typed : ∀ g, (.type g (K.type g), false) ∈ C) (wired : ∀ g i, (.wire g i (K.arg g i), false) ∈ C) :
    Derives (circuitFormula s f) C (m ^ (3 * s)) := by
  obtain ⟨α, wrong⟩ : ∃ α, ¬∃ val, ∀ g, K.CorrectAt α val g ∧ (g.val + 1 = s → val g = f α) := not_forall.1 fun right => by
    choose val right using right
    exact hard (Description.satisfiable ⟨K, val⟩ right)
  let z : Fin s ⊕ Fin s × Fin 2 → Var n s := Sum.elim (.val α) fun (g, i) => .arg α g i
  refine (split_all _ (fun i => splits_variable (z i) le) (by omega) Nat.one_pos fun C' more chosen => ?_).mono
    (List.Subset.refl _) (le_of_eq (by simp; ring))
  let x (v : Var n s) : Bool := (v, false) ∈ C'
  have fixed (i) : (z i, !x (z i)) ∈ C' := by
    by_cases mem : (z i, false) ∈ C'
    · simp [x, mem]
    · simpa [x, mem] using chosen i
  by_contra stuck
  exact wrong ⟨_, fun g => right_of_no_clause K α x g (more (typed g)) (fun i => more (wired g i)) (fun a => fixed (.inl a))
    (fun i => fixed (.inr (g, i))) fun A mem sub => stuck (.clause mem sub Nat.one_pos)⟩

theorem refute_formula (hard : ¬(circuitFormula s f).Satisfiable) :
    Derives (circuitFormula s f) [] ((n + s + 2) ^ (12 * s)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = (n + s + 2) ^ 2 := ⟨_, rfl⟩
  have large : 3 ≤ m := by linarith [Nat.pow_le_pow_left (Nat.le_add_left 2 (n + s)) 2]
  have types (g : Fin s) : Splits (circuitFormula s f) ((Op.all.map (.type g)).map (·, true)) m := by
    have nine : 3 ^ 2 ≤ m := hm ▸ Nat.pow_le_pow_left (by linarith [g.pos]) 2
    exact splits_clause (mem_forAll.2 ⟨g, by simp [exactlyOne]⟩) (le_trans (by simp [Op.all]) nine)
  have wires (p : Fin s × Fin 2) : Splits (circuitFormula s f) (((nodesBefore n p.1).map (.wire p.1 p.2)).map (·, true)) m := by
    refine splits_clause (mem_forAll.2 ⟨p.1, List.mem_append_left _ (List.mem_append_right _ (mem_forAll.2 ⟨p.2, .head _⟩))⟩) ?_
    rw [List.length_map, List.length_map]
    nlinarith [p.1.pos, length_nodesBefore_le (n := n) p.1]
  have derives := split_all (C := []) _ types (by omega) (by positivity) fun C _ typed =>
    split_all (c := m ^ (3 * s)) _ wires (by omega) (by positivity) fun C' more wired => by
      have typed (g) : ∃ op, (.type g op, false) ∈ C' := by have := typed g; grind
      have wired (g i) : ∃ a ∈ nodesBefore n g, (.wire g i a, false) ∈ C' := by have := wired (g, i); grind
      choose type typed using typed
      choose arg before wired using wired
      exact refute_circuit hard large ⟨type, arg, fun g i => mem_nodesBefore.1 (before g i)⟩ typed wired
  exact derives.mono (List.Subset.refl _) (le_of_eq (by rw [show 12 * s = 2 * (6 * s) by omega, pow_mul _ 2, ← hm]; simp; ring))

end CaseAnalysis

theorem trying_every_circuit : TryingEveryCircuit := by
  intro n s f hard
  have pos : 0 < s := Nat.pos_of_ne_zero fun zero =>
    hard ⟨fun _ => true, fun C mem => (mem_forAll.1 mem).elim fun g _ => (zero ▸ g).elim0⟩
  have refutation := CaseAnalysis.refute_formula hard
  have square : 6 * ((n + s + 2) ^ (12 * s)) ^ 2 ≤ (n + s + 2) ^ (26 * s) := calc
    _ ≤ 3 ^ 2 * ((n + s + 2) ^ (12 * s)) ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ (n + s + 2) ^ (2 * s) * ((n + s + 2) ^ (12 * s)) ^ 2 :=
      Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have linear := ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (by norm_num))).trans square
  exact ⟨refutation.toSumOfSquares.imp fun _ size => size.trans linear,
    fun K _ => (refutation.toPolynomialCalculus K).imp fun _ h => ⟨h.1, h.2.trans square⟩,
    refutation.toResolution.imp fun _ h => ⟨h.1, h.2.trans linear⟩⟩

end CircuitBounds
