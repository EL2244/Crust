import ShannonKEM.Sanity
/-!
# Tests of the costs of quantum programs, and of the quantum assumption
-/
noncomputable section
namespace ShannonKEM.KEM.Sanity
open Shared.Quantum

/-- If the syndrome determines the errors, a classical cost refutes the quantum assumption, whatever
the product and the depth. -/
theorem quantum_hardness_fails (p : SD) (pos : 0 < p.t) (lt : p.t < p.n)
    (long : 2 * p.n.choose p.t ≤ 2 ^ p.r) :
    ∃ W, ∀ Ξ maxDepth, 0 ≤ Ξ → 0 ≤ maxDepth → ¬ p.IsQuantumHard Ξ W maxDepth := by
  obtain ⟨W, easy⟩ := (hardness_depends_on_cost p pos lt).2.2 long
  exact ⟨W, fun Ξ D product depth hard =>
    easy (quantum_hardness_implies_classical p Ξ W D product depth hard)⟩

/-- This is the case for the eight instances of the quantum theorems. -/
theorem quantum_instances_can_be_decoded :
    ∀ L ∈ [quantumLevel1, quantumLevel1Short, quantumLevel3, quantumLevel5],
      ∀ p ∈ [L.keyProblem, L.slotProblem],
        ∃ W, ∀ Ξ maxDepth, 0 ≤ Ξ → 0 ≤ maxDepth → ¬ p.IsQuantumHard Ξ W maxDepth := by
  have each (p : SD) (h : 0 < p.t ∧ p.t < p.n ∧ p.n ≤ 2 ^ 19 ∧ 19 * p.t + 1 ≤ p.r) :=
    quantum_hardness_fails p h.1 h.2.1 <|
      calc 2 * p.n.choose p.t ≤ 2 * (2 ^ 19) ^ p.t := Nat.mul_le_mul_left _
            ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left h.2.2.1 _))
        _ = 2 ^ (19 * p.t + 1) := by rw [← pow_mul, pow_succ']
        _ ≤ 2 ^ p.r := Nat.pow_le_pow_right two_pos h.2.2.2
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> exact each _ (by decide)

/-! ## A small program -/

/-- A function of one bit, whose evaluation costs 100 gates in 7 layers. -/
abbrev slowFunction : QuantumInterface := { oneBitFunction with hashLayers := 7 }

/-- NOT on the first of two qubits. -/
def flipFirst : Gate (Fin 2) where
  arity := 1
  arity_le := by decide
  qubits := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
  matrix := .of fun z x => if z = x + 1 then 1 else 0
  unitary := by
    ext x y
    rw [Matrix.mul_apply, Finset.sum_eq_single (x + 1) (fun z _ h => by simp [h]) (by simp)]
    by_cases h : x = y <;> simp [h, Matrix.one_apply]

theorem flipFirst_apply (ψ : Ket (Bits (Fin 2))) (z) : flipFirst.apply ψ z = ψ (z + ![1, 0]) := by
  have other : ∀ (z : Bits (Fin 2)) (x : Bits (Fin 1)), x ≠ (fun _ => z 0 + 1) → (fun _ => z 0) ≠ x + 1 := by
    decide
  have same : ∀ z : Bits (Fin 2), (fun _ : Fin 1 => z 0) = (fun _ => z 0 + 1) + 1 := by decide
  refine (Finset.sum_eq_single (fun _ : Fin 1 => z 0 + 1)
    (fun x _ h => mul_eq_zero_of_left (ite_eq_right (other z x h)) _)
    fun h => absurd (Finset.mem_univ _) h).trans
    ((congrArg (· * _) (ite_eq_left (same z))).trans ((one_mul _).trans (congrArg ψ (funext ?_))))
  exact Fin.forall_fin_two.2 ⟨flipFirst.qubits.injective.extend_apply _ _ (0 : Fin 1),
    (Function.extend_apply' _ _ _ fun ⟨_, h⟩ => absurd h (by decide : (0 : Fin 2) ≠ 1)).trans
      (add_zero _).symm⟩

/-- NOT if the input is 1, a query, the instructions `between`, an exchange of names if the input is
1, and a measurement of the second qubit. -/
def smallProgram (between : List (Instruction slowFunction (Unit ⊕ Unit) (Fin 2))) :
    QuantumProgram slowFunction Unit Unit where
  Wire := Unit
  Qubit := Fin 2
  instructions := [.gates [([.inl ()], flipFirst)] (by simp), .queries 1 register] ++ between ++
    [.rename (.inl ()) 0 1, .measure 1 (fun _ => 1) fun _ => .inr ()]
  output _ := .inr ()

/-- On the input 1, the last two instructions accept with the probability that the first qubit
holds 1. -/
theorem ending (O : slowFunction.Oracles) (ψ : Ket (Bits (Fin 2))) {f : State (Unit ⊕ Unit) → ℝ}
    (accepts : ∀ s, f s = if s.wires (.inr ()) = 1 then 1 else 0) :
    mean (I := slowFunction) O f [.rename (.inl ()) 0 1, .measure 1 (fun _ => 1) fun _ => .inr ()]
      (.start 1) ψ = ‖ψ ![1, 0]‖ ^ 2 + ‖ψ ![1, 1]‖ ^ 2 := by
  have written (x : Bits (Fin 1)) : ((State.start (1 : Bits Unit)).write
      (fun _ : Fin 1 => (.inr () : Unit ⊕ Unit)) x).wires (.inr ()) = x 0 :=
    Function.Injective.extend_apply (f := fun _ : Fin 1 => (.inr () : Unit ⊕ Unit))
      (fun _ _ _ => Subsingleton.elim _ _) x _ 0
  have input : (State.start (W := Unit) (1 : Bits Unit)).wires (.inl ()) = 1 := rfl
  have all : (Finset.univ : Finset (Bits (Fin 2))) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by decide
  have swap (a b : Bit) : ![a, b] ∘ Equiv.swap (0 : Fin 2) 1 = ![b, a] :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  simp only [mean, accepts, written, input, ite_true]
  rw [Finset.sum_eq_single 1 (fun x _ h => mul_eq_zero_of_right _ (ite_eq_right fun e => h <|
    funext fun i => Subsingleton.elim 0 i ▸ e)) (by simp), ite_eq_left (by decide), mul_one, normSq, all,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [collapse, swap]
  rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
  simp

/-- A restart ends the count of layers, costs one classical step and no gate, and clears the qubits.
An exchange of names costs no gate and no layer. -/
theorem costs_of_a_small_program (O : slowFunction.Oracles) :
    ((smallProgram []).gates = 102 ∧ (smallProgram []).depth = 9 ∧
      (smallProgram []).classicalCost = 5 ∧ (smallProgram []).accepts O 1 = 1) ∧
    (smallProgram [.restart]).gates = 102 ∧ (smallProgram [.restart]).depth = 8 ∧
      (smallProgram [.restart]).classicalCost = 6 ∧ (smallProgram [.restart]).accepts O 1 = 0 := by
  have accepts (s : State (Unit ⊕ Unit)) (d) :
      @ite ℝ (s.wires ∘ (fun _ : Unit => .inr ()) = fun _ => 1) d 1 0 =
        if s.wires (.inr ()) = 1 then 1 else 0 := by
    by_cases h : s.wires (.inr ()) = 1
    exacts [(ite_eq_left (funext fun _ => h)).trans (ite_eq_left h).symm,
      (ite_eq_right fun e => h (congrFun e ())).trans (ite_eq_right h).symm]
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, rfl, rfl, rfl, ?_⟩
  · have asked (φ : Ket (Bits (Fin 2))) (z) : applyQueries (O ()) register φ z =
        φ (z + ![0, O () (fun _ => z 0) ()]) := congrArg (fun y => φ (z + y)) <|
      funext <| Fin.forall_fin_two.2 ⟨register.injective.extend_apply _ _ (0, .inl ()),
        register.injective.extend_apply _ _ (0, .inr ())⟩
    have flipped (z) : applyGates (State.start (W := Unit) (1 : Bits Unit)).wires [([.inl ()], flipFirst)]
        zeroState z = zeroState (z + ![1, 0]) := by
      rw [applyGates, List.foldl_cons, List.foldl_nil,
        ite_eq_left fun _ h => List.mem_singleton.1 h ▸ rfl, flipFirst_apply]
    have value (b : Bit) : ‖zeroState (Q := Fin 2) (![1, 0] + ![0, b] + ![1, 0])‖ ^ 2 +
        ‖zeroState (Q := Fin 2) (![1, 1] + ![0, b] + ![1, 0])‖ ^ 2 = 1 := by
      have both : b = 0 ∨ b = 1 := by revert b; decide
      rcases both with rfl | rfl <;> simp only [zeroState]
      · rw [ite_eq_left (by decide), ite_eq_right (by decide)]; simp
      · rw [ite_eq_right (by decide), ite_eq_left (by decide)]; simp
    refine (ending O _ fun s => accepts s _).trans ?_
    exact (congrArg₂ (‖·‖ ^ 2 + ‖·‖ ^ 2) ((asked _ _).trans (flipped _))
      ((asked _ _).trans (flipped _))).trans (value _)
  · refine mul_eq_zero_of_right _ ((ending O zeroState fun s => accepts s _).trans ?_)
    simp only [zeroState]
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    simp

end ShannonKEM.KEM.Sanity
