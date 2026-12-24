import EquivalenceEncryption.Computers.Phases
import Shared.Quantum.Circuits.Conditions

/-! # A circuit that is chosen by some of the qubits

Suppose that a classical machine writes a circuit `V y` for each string `y`. Then one quantum circuit applies `V y` to a second
register whenever the first holds `y`, also in superposition. This is `selectedBy V`.

The reason is that every standard gate with the target `t`, and also the identity, is a *sandwich* `D H D' H D''`, where `H` is the
Hadamard gate on `t` and the other factors are diagonal. So the Hadamard gates can be laid out in advance, two for each step and
each qubit, and only the phases between them depend on `y`. -/

noncomputable section
namespace EquivalenceEncryption.Circuits
open Matrix Function Complexity Shared.Quantum

/-! ## Every gate is a sandwich -/

section Sandwich
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Three diagonal operators, with a Hadamard gate on `t` between each and the next. -/
def sandwich (t : ι) (θ : (ι → Bool) → ℕ × ℕ × ℕ) : Op (ι → Bool) :=
  eighthTurns (fun z => (θ z).1) * hadamardOn t * eighthTurns (fun z => (θ z).2.1) * hadamardOn t * eighthTurns fun z => (θ z).2.2

omit [DecidableEq ι] in
theorem eighthTurns_zero : (eighthTurns fun _ : ι → Bool => 0) = 1 := by simp [eighthTurns]

/-- With nothing between them, the two Hadamard gates cancel. -/
theorem sandwich_diagonal (t : ι) (θ : (ι → Bool) → ℕ) : (sandwich t fun z => (θ z, 0, 0)) = eighthTurns θ := by
  simp only [sandwich, eighthTurns_zero, Matrix.mul_one, Matrix.mul_assoc, hadamardOn_mul_self]

/-- Between two Hadamard gates, a change of sign becomes a flip of the bit. -/
theorem sandwich_flip (t : ι) (φ : (ι → Bool) → Bool) (hφ : ∀ z b, φ (update z t b) = φ z) :
    (sandwich t fun z => (0, if φ z && z t then 4 else 0, 0)) = basisMap fun z => update z t (z t ^^ φ z) := by
  simp only [sandwich, eighthTurns_zero, Matrix.mul_one, Matrix.one_mul, ← hadamardOn_sign_hadamardOn t φ hφ]
  simp only [eighthTurns, pow_ite, pow_zero, eighthTurn_pow_four, Bool.and_comm]

/-- The identity `S H S H S = exp (π i / 4) H`. -/
theorem sandwich_hadamard (t : ι) :
    (sandwich t fun z => (if z t then 2 else 0, (if z t then 2 else 0) + 7, if z t then 2 else 0)) = hadamardOn t := by
  have turn : eighthTurn = (((√2)⁻¹ : ℝ) : ℂ) * (1 + Complex.I) := by
    rw [eighthTurn, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      Real.sqrt_div_self]
    ring
  have half := invSqrtTwo_mul_self
  refine ext_ket fun x => funext fun y => ?_
  simp only [sandwich, eighthTurns, ← mulVec_mulVec, hadamardOn_mulVec, mulVec_diagonal, update_idem, update_self]
  generalize (((√2)⁻¹ : ℝ) : ℂ) = r, ket x (update y t false) = u, ket x (update y t true) = v at turn half ⊢
  have quarter : eighthTurn ^ 2 = Complex.I := by rw [turn]; linear_combination 2 * Complex.I * half + r ^ 2 * Complex.I_sq
  have back : eighthTurn ^ 7 = r * (1 - Complex.I) := by
    rw [show 7 = 4 + 2 + 1 from rfl, pow_succ, pow_add, eighthTurn_pow_four, quarter, turn]
    linear_combination -r * Complex.I_sq
  have square := Complex.I_sq
  cases y t <;> simp only [Bool.false_eq_true, ite_true, ite_false, pow_add, pow_zero, quarter, back] <;>
    clear turn quarter back <;> grind

/-- The gate is proper, and its last qubit is `t`. -/
def Targets (g : Gate ι) (t : ι) : Prop := Proper g ∧ g.2.getLast? = some t

open Classical in
/-- The phases that make the sandwich on `t` equal to `g` if `t` is its target, and to the identity otherwise. -/
def phases (g : Gate ι) (t : ι) (z : ι → Bool) : ℕ × ℕ × ℕ :=
  let ifSet (k : ℕ) := if g.2.all z then k else 0
  if Targets g t then
    if g.1 < 3 then (0, ifSet 4, 0) else if g.1 = 3 then (ifSet 2, ifSet 2 + 7, ifSet 2) else (ifSet (g.1 - 4), 0, 0)
  else (0, 0, 0)

theorem sandwich_of_not_targets {g : Gate ι} {t : ι} (h : ¬Targets g t) : sandwich t (phases g t) = 1 := by
  rw [← eighthTurns_zero, ← sandwich_diagonal t]
  exact congrArg _ (funext fun _ => ite_eq_right h)

theorem sandwich_of_targets {g : Gate ι} {t : ι} (h : Targets g t) : sandwich t (phases g t) = gateOp g := by
  obtain ⟨k, l⟩ := g
  obtain ⟨controls, rfl⟩ : ∃ controls, l = controls ++ [t] := List.getLast?_eq_some_iff.1 h.2
  have length : controls.length = if k < 3 then k else 0 := by have := h.1.1; split_ifs at this ⊢ <;> simpa using this
  have distinct : (controls ++ [t]).Nodup := h.1.2
  rw [show phases _ t = _ from funext fun _ => ite_eq_left h]
  match k with
  | 0 =>
    obtain rfl := List.length_eq_zero_iff.1 length
    simpa [gateOp_not] using sandwich_flip t (fun _ => true) fun _ _ => rfl
  | 1 =>
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 length
    have hi : i ≠ t := by simpa using distinct
    simpa [gateOp_cnot hi] using sandwich_flip t (· i) (by simp [hi])
  | 2 =>
    obtain ⟨i, j, rfl⟩ := List.length_eq_two.1 length
    obtain ⟨⟨hij, hi⟩, hj⟩ : (i ≠ j ∧ i ≠ t) ∧ j ≠ t := by simpa using distinct
    simpa [gateOp_toffoli hij hi hj, and_assoc] using sandwich_flip t (fun z => z i && z j) (by simp [hi, hj])
  | 3 =>
    obtain rfl := List.length_eq_zero_iff.1 length
    simpa [gateOp_hadamard] using sandwich_hadamard t
  | k + 4 =>
    have large : ¬k + 4 < 3 := by omega
    obtain rfl := List.length_eq_zero_iff.1 (length.trans (ite_eq_right large))
    simpa [gateOp_phase, large] using sandwich_diagonal t fun z => if z t then k else 0

/-- So a gate is the product of one sandwich on every qubit. -/
theorem gateOp_eq_prod [Coded ι] (g : Gate ι) : gateOp g = ((allOf ι).map fun t => sandwich t (phases g t)).prod := by
  by_cases! h : ∃ t, Targets g t
  · obtain ⟨t, target⟩ := h
    rw [List.prod_map_eq_pow_single t _ fun s ne _ =>
        sandwich_of_not_targets fun hs => ne (Option.some.inj (hs.2.symm.trans target.2)),
      List.count_eq_one_of_mem nodup_allOf (mem_allOf t), pow_one, sandwich_of_targets target]
  · rw [List.prod_eq_one (List.forall_mem_map.2 fun t _ => sandwich_of_not_targets (h t))]
    obtain ⟨k, _ | ⟨i, l⟩⟩ := g
    · exact gateOp_nil k
    · exact gateOp_of_not_proper fun proper => h _ ⟨proper, List.getLast?_cons⟩

/-- A circuit can be filled up to any length with gates that do nothing. -/
theorem circuitOp_eq_prod_getD {T : ℕ} (c : List (Gate ι)) (le : c.length ≤ T) :
    circuitOp c = ((List.finRange T).map fun j => gateOp (c.getD j.val (0, []))).prod := by
  induction c generalizing T with
  | nil => exact (List.prod_eq_one (List.forall_mem_map.2 fun _ _ => gateOp_nil 0)).symm
  | cons g c ih =>
    obtain ⟨T, rfl⟩ : ∃ S, T = S + 1 := ⟨T - 1, by rw [List.length_cons] at le; omega⟩
    rw [circuitOp_cons, ih (Nat.le_of_succ_le_succ le), List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    rfl

end Sandwich

/-! ## Selecting an operator -/

section Selected
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem selectedBy_eighthTurns (θ : (κ → Bool) → (ι → Bool) → ℕ) :
    (selectedBy fun y => eighthTurns (θ y)) = eighthTurns fun z => θ (fun k => z (.inl k)) fun i => z (.inr i) :=
  selectedBy_diagonal _

theorem selectedBy_prod {β : Type} (l : List β) (U : β → (κ → Bool) → Op (ι → Bool)) :
    (selectedBy fun y => (l.map fun b => U b y).prod) = (l.map fun b => selectedBy (U b)).prod := by
  induction l with
  | nil => exact selectedBy_one
  | cons b l ih => simp only [List.map_cons, List.prod_cons, ← ih, selectedBy_mul]

end Selected

variable {α : Type} {e : α → Tree} {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
  [∀ a, Coded (κ a)] [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]

/-- The phases of a sandwich may depend on the first register. -/
theorem applicable_selected_sandwich {t : ∀ a, ι a} {θ : ∀ a, (κ a → Bool) → (ι a → Bool) → ℕ × ℕ × ℕ} (hκ : Listed e κ)
    (hι : Listed e ι) (ht : PTime e t) (hθ : PTime (ext e fun a => (κ a → Bool) × (ι a → Bool)) fun x => θ x.1 x.2.1 x.2.2) :
    Applicable e fun a => selectedBy fun y => sandwich (t a) (θ a y) := by
  have hadamard : Applicable e fun a => selectedBy fun _ : κ a → Bool => hadamardOn (t a) :=
    ((Buildable.of_circuit (c := fun a => [(3, [t a])]) (by polytime)).applicable.onWires (fun _ => .inr) (.inr .var)).congr
      fun a => by rw [selectedBy_const, circuitOp_cons, circuitOp_nil, Matrix.mul_one, gateOp_hadamard]
  have diagonal (part : ℕ × ℕ × ℕ → ℕ) (fast : PolyTime part) :
      Applicable e fun a => selectedBy fun y => eighthTurns fun z => part (θ a y z) := by
    simp only [selectedBy_eighthTurns]
    exact applicable_eighthTurns (hκ.sum hι) (by polytime)
  exact (((((diagonal (·.1) (by polytime)).mul hadamard).mul (diagonal (·.2.1) (by polytime))).mul hadamard).mul
    (diagonal (·.2.2) (by polytime))).congr fun a => by simp only [selectedBy_mul, sandwich]

/-- So may a whole gate. -/
theorem applicable_selected_gate {g : ∀ a, (κ a → Bool) → Gate (ι a)} (hκ : Listed e κ) (hι : Listed e ι)
    (hg : PTime (ext e fun a => κ a → Bool) fun x => g x.1 x.2) : Applicable e fun a => selectedBy fun y => gateOp (g a y) := by
  simp only [gateOp_eq_prod, selectedBy_prod]
  exact .prod hι.bounded (.allOf hι)
    (applicable_selected_sandwich (hκ.pull _ ptree_ext) (hι.pull _ ptree_ext) .var (by polytime))

/-- **A quantum computer can apply a circuit that a classical machine writes from the contents of other qubits.** -/
theorem Buildable.selected {V : ∀ a, (κ a → Bool) → Op (ι a → Bool)} (h : Buildable (ext e fun a => κ a → Bool) fun x => V x.1 x.2)
    (hκ : Listed e κ) (hι : Listed e ι) : Applicable e fun a => selectedBy (V a) := by
  obtain ⟨c, hc, eq⟩ := h
  obtain ⟨T, hT, le⟩ := exists_common_bound hc.length (by ptime)
  have steps (a : α) : V a = fun y => ((List.finRange (T a)).map fun j => gateOp ((c ⟨a, y⟩).getD j.val (0, []))).prod :=
    funext fun y => (eq ⟨a, y⟩).symm.trans (circuitOp_eq_prod_getD _ (le ⟨a, y⟩))
  have gate := applicable_selected_gate (e := ext e fun a => Fin (T a)) (g := fun x y => (c ⟨x.1, y⟩).getD x.2.val (0, []))
    (hκ.pull _ ptree_ext) (hι.pull _ ptree_ext)
    (.getD (hc.pull _ (ptree_ext.ext_map fun a => κ a → Bool)) (by ptime) (by ptime))
  exact (Applicable.prod (U := fun a (j : Fin (T a)) => selectedBy fun y => gateOp ((c ⟨a, y⟩).getD j.val (0, [])))
    (Listed.fin hT).bounded (.finRange hT) gate).congr fun a => (congrArg selectedBy (steps a)).trans (selectedBy_prod ..)

end EquivalenceEncryption.Circuits
