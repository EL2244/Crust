import ShannonKEM.Quantum.Watching.Backwards
/-!
# One-way to hiding with logarithmic loss

Run the attacker's circuit, flip the sign of her accepting states, and run the circuit backwards. We
follow one number, the amplitude with which this run returns to its initial state undetected. Under
full measurements it is the same for both oracles. Without measurements it is `1 - 2 Pr[accept]`. In
between it cannot change faster than detections occur.

More exactly, it changes by at most the geometric mean of the detections in the two halves of the run,
as in the paper's lemma for a forward run. We keep this form, since the first half alone is a cheaper
program and is caught less often.
-/
noncomputable section
namespace ShannonKEM.KEM.Watching
open Classical Shared.Quantum
variable {I : QuantumInterface} {W Q In : Type}

/-- The gate that flips the sign of the states in which the qubit `q` is 1. -/
def signGate (q : Q) : Gate Q where
  arity := 1
  arity_le := by decide
  qubits := ⟨fun _ => q, fun a b _ => Subsingleton.elim a b⟩
  matrix := Matrix.diagonal fun x => if x 0 = 1 then -1 else 1
  unitary := by
    simp only [IsUnitary, IsIsometry, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1; funext x
    by_cases h : x 0 = 1 <;> simp [h]

theorem signGate_apply (q : Q) (ψ : Ket (Bits Q)) (y : Bits Q) :
    (signGate q).apply ψ y = (if y q = 1 then -1 else 1) * ψ y := by
  rw [Gate.apply, Finset.sum_eq_single (y ∘ (signGate q).qubits), extend_comp_self]
  · exact congrArg (· * ψ y) (Matrix.diagonal_apply_eq _ _)
  · exact fun x _ h => mul_eq_zero_of_left (Matrix.diagonal_apply_ne _ h.symm) _
  · simp

/-- The forward-backward run. -/
def echo (circuit : List (Instruction I W Q)) (answer : Q) : List (Instruction I W Q) :=
  circuit ++ .gates [([], signGate answer)] (List.pairwise_singleton _ _) :: backwards circuit

theorem backwards_echo (circuit : List (Instruction I W Q)) (answer : Q) :
    backwards (echo circuit answer) = echo circuit answer := by
  have : inverseGate (signGate answer) = signGate answer := by
    simp only [inverseGate, signGate, Matrix.diagonal_conjTranspose]
    congr 2; funext x
    by_cases h : x 0 = 1 <;> simp [h]
  simp only [echo, backwards, List.map_append, List.map_cons, List.map_reverse, List.map_map,
    Function.comp_def, inverse_inverse]
  simp [inverse, this]

theorem reversible_echo {circuit : List (Instruction I W Q)} (h : ∀ i ∈ circuit, i.Reversible)
    (answer : Q) : ∀ i ∈ echo circuit answer, i.Reversible := by
  simp only [echo, backwards, List.mem_append, List.mem_cons, List.mem_reverse, List.mem_map]
  rintro _ (hi | rfl | ⟨i, hi, rfl⟩)
  · exact h _ hi
  · trivial
  · have := h i hi
    cases i <;> exact this

variable [Fintype Q] [DecidableEq Q] (O : I.Oracles) (wires : Bits W)
  (circuit : List (Instruction I W Q)) (answer : Q)

/-- The amplitude with which the forward-backward run returns to its initial state undetected. -/
def returning (S : I.QuerySet) (z : ℝ) : ℝ :=
  (braket zeroState (through O wires S z (echo circuit answer) zeroState)).re

theorem through_echo (S : I.QuerySet) (z : ℝ) (ψ : Ket (Bits Q)) :
    through O wires S z (echo circuit answer) ψ =
      through O wires S z (backwards circuit) ((signGate answer).apply (through O wires S z circuit ψ)) := by
  simp [through, echo, plain, unseen, applyGates]

theorem returning_eq (S : I.QuerySet) (z : ℝ) : returning O wires circuit answer S z =
    (braket ((signGate answer).apply (through O wires S z circuit zeroState))
      (through O wires S z circuit zeroState)).re := by
  rw [returning, through_echo, re_braket_comm, ← through_adjoint]

theorem lost_echo (S : I.QuerySet) (z : ℝ) (ψ : Ket (Bits Q)) :
    lost O wires S z (echo circuit answer) ψ = lost O wires S z circuit ψ +
      lost O wires S z (backwards circuit) ((signGate answer).apply (through O wires S z circuit ψ)) := by
  have same (φ : Ket (Bits Q)) : normSq ((signGate answer).apply φ) = normSq φ :=
    Finset.sum_congr rfl fun y _ => by rw [signGate_apply]; split_ifs <;> simp
  simp only [lost, through_echo, same]
  ring

/-- The probability that the circuit accepts. -/
def accepting : ℝ :=
  ∑ y : Bits Q, if y answer = 1 then ‖through O wires noQuery 1 circuit zeroState y‖ ^ 2 else 0

/-- Without measurements, the amplitude of a return determines the probability of acceptance. -/
theorem returning_one (S : I.QuerySet) :
    returning O wires circuit answer S 1 = 1 - 2 * accepting O wires circuit answer := by
  have unit := ((through_one_unitary O wires noQuery circuit).normSq_eq zeroState).trans normSq_zeroState
  rw [returning_eq, accepting, show through O wires S 1 circuit zeroState =
    through O wires noQuery 1 circuit zeroState by simp only [through, unseen_one]]
  generalize through O wires noQuery 1 circuit zeroState = ψ at unit
  rw [← unit]
  simp only [braket_def, normSq, signGate_apply, Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Complex.sq_norm, Complex.normSq_apply]
  exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp <;> ring

/-- The amplitude of a return cannot change faster than detections occur. -/
theorem Neighbors.returning_sub_le {z z' : ℝ} (h : Neighbors z z') (S : I.QuerySet) :
    |returning O wires circuit answer S z - returning O wires circuit answer S z'| ≤ 4161 / 47600 *
      (33 / 28 * (lost O wires S z circuit zeroState + lost O wires S z' circuit zeroState) +
        4 / 7 * (lost O wires S z (echo circuit answer) zeroState +
          lost O wires S z' (echo circuit answer) zeroState)) := by
  have symmetric (ψ φ : Ket (Bits Q)) :
      (braket ((signGate answer).apply ψ) φ).re = (braket ((signGate answer).apply φ) ψ).re := by
    simp only [braket_def, signGate_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp <;> ring
  have one := abs_le.1 (h.through_sub_le O wires S circuit zeroState
    ((signGate answer).apply (through O wires S z' circuit zeroState)))
  have two := abs_le.1 (h.symm.through_sub_le O wires S circuit zeroState
    ((signGate answer).apply (through O wires S z circuit zeroState)))
  rw [symmetric] at one
  simp only [returning_eq, lost_echo, abs_le]
  constructor <;> linarith

theorem returning_sub_one_le {z : ℝ} (hz : 0 ≤ z ∧ z ≤ 1) (S : I.QuerySet)
    (weak : ((circuit.map Instruction.queryCount).sum : ℕ) * (1 - z) ≤ 1 / 4) :
    |returning O wires circuit answer S z - (1 - 2 * accepting O wires circuit answer)| ≤
      lost O wires S z (echo circuit answer) zeroState := by
  have twice : ((echo circuit answer).map Instruction.queryCount).sum =
      2 * (circuit.map Instruction.queryCount).sum := by
    rw [echo, List.map_append, List.sum_append, List.map_cons, List.sum_cons, queryCount_backwards]
    simp only [Instruction.queryCount]
    omega
  rw [← returning_one O wires circuit answer S]
  refine (through_sub_one_le O wires S _ _ _ hz).trans ?_
  rw [backwards_echo, twice, Nat.cast_mul, Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_right weak (lost_nonneg O wires S (echo circuit answer) zeroState hz)]

/-! ## The classical part -/

theorem watched_circuit (S : I.QuerySet) (z prize : ℝ) (f : State W → ℝ) (s : State W)
    (h : ∀ i ∈ circuit, i.Reversible) (rest : List (Instruction I W Q)) (ψ : Ket (Bits Q)) :
    watched O S S z prize f (circuit ++ rest) s ψ = lost O s.wires S z circuit ψ * prize +
      watched O S S z prize f rest s (through O s.wires S z circuit ψ) := by
  induction circuit generalizing ψ with
  | nil => simp [lost, through]
  | cons i l ih =>
    replace ih := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    replace h := h i List.mem_cons_self
    cases i <;> first
      | exact h.elim
      | simp only [List.cons_append, watched, ih, lost_cons, through_cons, plain, unseen, damp_one,
          detected_one]
        ring

/-- None of the steps is a query in `S`. -/
def Avoids (S : I.QuerySet) : List (Step I.toInterface W) → State W → Prop
  | [], _ => True
  | step :: steps, s => ¬ Asks S s step ∧ Avoids S steps (step.run O s)

theorem watched_steps (S : I.QuerySet) (z prize : ℝ) (f : State W → ℝ)
    (steps : List (Step I.toInterface W)) (s : State W) (ψ : Ket (Bits Q)) :
    watched O S S z prize f (steps.map .classical ++ circuit) s ψ =
      if Avoids O S steps s then watched O S S z prize f circuit (steps.foldl (Step.run O) s) ψ
      else normSq ψ * prize := by
  induction steps generalizing s with
  | nil => simp [Avoids]
  | cons step steps ih => by_cases h : Asks S s step <;> simp [watched, Avoids, h, ih]

theorem avoids_noQuery (steps : List (Step I.toInterface W)) (s : State W) :
    Avoids O noQuery steps s := by
  induction steps generalizing s with
  | nil => trivial
  | cons step steps ih => exact ⟨not_asks_noQuery s step, ih _⟩

theorem Avoids.congr {O O' : I.Oracles} {S : I.QuerySet} (agree : ∀ k q, ¬ S k q → O k q = O' k q)
    {steps : List (Step I.toInterface W)} {s : State W} (h : Avoids O S steps s) :
    Avoids O' S steps s ∧ steps.foldl (Step.run O') s = steps.foldl (Step.run O) s := by
  induction steps generalizing s with
  | nil => exact ⟨trivial, rfl⟩
  | cons step steps ih =>
    simp only [Avoids, List.foldl_cons, ← run_congr agree h.1]
    exact ⟨⟨h.1, (ih h.2).1⟩, (ih h.2).2⟩

section
variable (E : QuantumProgram I In Unit) {steps : List (Step I.toInterface (In ⊕ E.Wire))}
  {circuit : List (Instruction I (In ⊕ E.Wire) E.Qubit)} {answer : E.Qubit}
  (reversible : ∀ i ∈ circuit, Instruction.Reversible i)
  (form : E.instructions = List.map .classical steps ++ circuit ++
    [.measure 1 (fun _ => answer) fun _ => E.output ()])
  {D : QuantumProgram I In Unit}
  (hD : D = { E with instructions := steps.map .classical ++ echo circuit answer })
include reversible form hD

/-- The advantage on one pair, in terms of the detections in `E` and in its forward-backward run `D`. -/
theorem Pair.advantage_le_echo {J : ℕ}
    (weak : ((circuit.map Instruction.queryCount).sum : ℕ) * (1 - strength J) ≤ 1 / 4) (w : Pair I In) :
    w.advantage E ≤ ∑ j ∈ Finset.range J, 4161 / 47600 *
        (33 / 28 * (w.detection E (strength j) + w.detection E (strength (j + 1))) +
          4 / 7 * (w.detection D (strength j) + w.detection D (strength (j + 1)))) +
      w.detection D (strength J) := by
  obtain ⟨x, O, O', S, agree⟩ := w
  have forward (O z) : caught E z O S S x = if Avoids O S steps (.start x)
      then lost O (steps.foldl (Step.run O) (.start x)).wires S z circuit zeroState else 1 := by
    rw [caught, form, List.append_assoc, watched_steps, watched_circuit _ _ _ _ _ _ _ reversible]
    simp [watched]
  have both (O z) : caught D z O S S x = if Avoids O S steps (.start x)
      then lost O (steps.foldl (Step.run O) (.start x)).wires S z (echo circuit answer) zeroState else 1 := by
    have run (s) := watched_circuit O _ S z 1 (fun _ => 0) s (reversible_echo reversible answer) [] zeroState
    simp only [List.append_nil] at run
    subst hD
    simp [caught, watched_steps, run, watched]
  simp only [Pair.advantage, Pair.detection, forward, both]
  by_cases clean : Avoids O S steps (.start x)
  · obtain ⟨clean', same⟩ := clean.congr agree
    have accepts (O) :
        E.accepts O x = accepting O (steps.foldl (Step.run O) (.start x)).wires circuit answer := by
      rw [QuantumProgram.accepts, QuantumProgram.prob, ← watched_noQuery (z := 1) (prize := 0), form,
        List.append_assoc, watched_steps, ite_eq_left (avoids_noQuery _ _ _),
        watched_circuit _ _ _ _ _ _ _ reversible, mul_zero, zero_add, accepting]
      generalize through O _ noQuery 1 circuit zeroState = ψ
      have output (s : State (In ⊕ E.Wire)) (b : Bits (Fin 1)) :
          ((s.write (fun _ => E.output ()) b).wires ∘ E.output = fun _ => 1) ↔ b = fun _ => 1 := by
        have : (s.write (fun _ : Fin 1 => E.output ()) b).wires (E.output ()) = b 0 :=
          Function.Injective.extend_apply (f := fun _ : Fin 1 => E.output ())
            (fun a b _ => Subsingleton.elim a b) _ _ 0
        exact ⟨fun h => funext fun i => by rw [Subsingleton.elim i 0, ← this]; exact congrFun h (),
          fun h => funext fun _ => this.trans (congrFun h 0)⟩
      simp only [watched, output, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : y answer = 1 <;> simp [collapse, funext_iff, h]
    simp only [ite_eq_left clean, ite_eq_left clean', accepts, same]
    generalize (steps.foldl (Step.run O) (.start x)).wires = wires
    let u j := (returning O wires circuit answer S (strength j) -
      returning O' wires circuit answer S (strength j)) / 2
    have full (ψ) (i : Instruction I _ E.Qubit) :
        plain O wires i (damp (unseen S 0 i) ψ) = plain O' wires i (damp (unseen S 0 i) ψ) := by
      cases i <;> simp only [plain, unseen, applyQueries_damp_zero (agree I.hash)]
    have first : u 0 = 0 := by simp only [u, strength_zero, returning, through, full, sub_self, zero_div]
    refine le_trans ?_ (add_le_add (telescope (u := u) (fun j => ?_) J) le_rfl) <;> rw [abs_le]
    · have last (O) := abs_le.1 (returning_sub_one_le O wires circuit answer (strength_mem J) S weak)
      have := abs_le.1 (le_refl |u 0 - u J|)
      constructor <;> linarith [last O, last O', show u J = (_ - _) / 2 from rfl]
    · have next (O) := abs_le.1 ((neighbors_strength j).returning_sub_le O wires circuit answer S)
      unfold u
      constructor <;> linarith [next O, next O']
  · -- A classical query in `S` is always detected.
    have clean' : ¬ Avoids O' S steps (.start x) := fun h =>
      clean (h.congr fun k q hq => (agree k q hq).symm).1
    simp only [ite_eq_right clean, ite_eq_right clean']
    exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => by norm_num)
      (abs_le.2 ⟨by linarith [E.accepts_nonneg O x, E.accepts_le_one O' x],
        by linarith [E.accepts_nonneg O' x, E.accepts_le_one O x]⟩)

/-- **One-way to hiding with logarithmic loss.** Let a circuit with `2 ^ y` queries be caught with
probability at most `p`, and its forward-backward run with probability at most `4 p`. Then its advantage is
at most about `√3 ln (2 ^ y) · p`. -/
theorem one_way_to_hiding_echo {r : Resources} (hE : E.Within r) {y : ℕ} (few : r.queries ≤ 2 ^ y)
    {μ : Law (Pair I In)} {p : ℝ} (p0 : 0 ≤ p) (forward : RarelyCaught E μ p)
    (both : RarelyCaught D μ (4 * p)) : μ.ex (Pair.advantage E) ≤ (1212 / 1000 * y + 77 / 10) * p := by
  have count : (((circuit.map Instruction.queryCount).sum : ℕ) : ℝ) ≤ 2 ^ y :=
    le_trans (Nat.cast_le.2 (by simp only [form, List.map_append, List.sum_append]; omega))
      (hE.queries.trans few)
  refine (μ.ex_mono (Pair.advantage_le_echo E reversible form hD (J := 2 * (y + 3))
    ((mul_le_mul count (one_sub_strength _) (sub_nonneg.2 (strength_mem _).2) (by positivity)).trans_eq
      (by rw [pow_add]; field_simp; norm_num)))).trans ?_
  simp only [Law.ex_add, Law.ex_sum, Law.ex_const_mul]
  refine (add_le_add (Finset.sum_le_sum (g := fun _ => 606 / 1000 * p) fun j _ => ?_) le_rfl).trans ?_
  · linarith [forward _ (strength_mem j), forward _ (strength_mem (j + 1)), both _ (strength_mem j),
      both _ (strength_mem (j + 1))]
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    linarith [both _ (strength_mem (2 * (y + 3)))]

end
end ShannonKEM.KEM.Watching
