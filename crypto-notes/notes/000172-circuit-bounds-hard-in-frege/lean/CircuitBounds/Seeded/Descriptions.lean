import CircuitBounds.Seeded.Circuits
import Shared.ProofSystems.Resolution.Basic
/-!
# What the clauses of Circuit_s(f) say

A circuit, with a claimed value for each gate on each input, gives an assignment to the variables of the formula. Each clause
holds as soon as one gate is right on one input.
-/
noncomputable section
namespace CircuitBounds
open ProofSystems
variable {V : Type} {n s : ℕ} {x : V → Bool} {f : Input n → Bool}

/-! ## The building blocks -/

@[simp] theorem mem_forAll {I : Type} [Fintype I] {Φ : I → CNF V} {C : Clause V} : C ∈ forAll Φ ↔ ∃ i, C ∈ Φ i := by
  simp [forAll]

theorem holds_whenever {z : V} {Φ : CNF V} : (whenever z Φ).Holds x ↔ (x z = true → Φ.Holds x) := by
  simp only [whenever, CNF.Holds, List.forall_mem_map, Clause.holds_cons]
  cases x z <;> simp

theorem holds_exactlyOne [DecidableEq V] {zs : List V} :
    (exactlyOne zs).Holds x ↔ ∃ z ∈ zs, ∀ z' ∈ zs, (x z' = true ↔ z' = z) := by
  have some : Clause.Holds (zs.map (·, true)) x ↔ ∃ z ∈ zs, x z = true := by simp [Clause.Holds]
  simp only [exactlyOne, CNF.Holds, List.forall_mem_cons, List.forall_mem_flatMap, List.forall_mem_map, some,
    Clause.holds_cons, Clause.not_holds_nil, List.mem_filter]
  grind

theorem holds_gateClauses {y a b : V} {op : Op} : (gateClauses y a b op).Holds x ↔ x y = op.apply (x a) (x b) := by
  cases op <;> simp only [gateClauses, CNF.Holds, List.forall_mem_cons, Clause.holds_cons, Clause.not_holds_nil, Op.apply] <;>
    cases x y <;> cases x a <;> cases x b <;> simp

theorem holds_equalsNode {x : Var n s → Bool} {y : Var n s} {α : Input n} {a : Node n s} :
    (equalsNode y α a).Holds x ↔ x y = a.value α fun g => x (.val α g) := by
  cases a <;> simp [equalsNode, CNF.Holds, Clause.holds_cons, Clause.not_holds_nil]
  grind

theorem Op.mem_all (op : Op) : op ∈ Op.all := by cases op <;> simp [Op.all]

theorem mem_nodesBefore {g : Fin s} {a : Node n s} : a ∈ nodesBefore n g ↔ ∀ b, a = .gate b → b < g := by
  rcases a with (_ | _) | _ | _ <;> simp [nodesBefore]

theorem length_nodesBefore_le (g : Fin s) : (nodesBefore n g).length ≤ n + s + 2 := by
  have := (List.length_filter_le (· < g) (List.finRange s)).trans_eq List.length_finRange
  simp only [nodesBefore, List.length_append, List.length_map, List.length_finRange, List.length_cons, List.length_nil]
  omega

theorem length_le_of_mem_gateClauses {V : Type} {y a b : V} {op : Op} : ∀ C ∈ gateClauses y a b op, C.length ≤ 3 := by
  cases op <;> simp [gateClauses]

/-- The only wide clauses of Circuit_s(f) say that an argument is some node. -/
theorem short_or_wires {C : Clause (Var n s)} (mem : C ∈ circuitFormula s f) :
    C.length ≤ 4 ∨ ∃ g i, C = ((nodesBefore n g).map (.wire g i)).map (·, true) := by
  simp only [circuitFormula, exactlyOne, whenever, mem_forAll, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.mem_map] at mem
  obtain ⟨g, ((rfl | ⟨_, _, _, _, rfl⟩) | ⟨i, rfl | ⟨_, _, _, _, rfl⟩⟩) |
    ⟨α, (⟨i, a, -, C, mem, rfl⟩ | ⟨op, -, C, mem, rfl⟩) | mem⟩⟩ := mem
  · exact .inl (by simp [Op.all])
  · exact .inl (by simp)
  · exact .inr ⟨g, i, rfl⟩
  · exact .inl (by simp)
  · exact .inl (by revert C; cases a <;> simp [equalsNode])
  · exact .inl (Nat.succ_le_succ (length_le_of_mem_gateClauses C mem))
  · exact .inl (by split at mem <;> simp_all)

/-! ## Descriptions -/

/-- A circuit, with a claimed value for each gate on each input. -/
structure Description (n s : ℕ) extends Circuit n s where
  val : Input n → Fin s → Bool

namespace Description
variable (K : Description n s)

/-- The gate `g` is evaluated correctly on `α`, and if it is the last gate, it agrees with `f`. -/
def RightAt (f : Input n → Bool) (α : Input n) (g : Fin s) : Prop :=
  K.CorrectAt α (K.val α) g ∧ (g.val + 1 = s → K.val α g = f α)

/-- The intended meaning of the variables of Circuit_s(f). -/
@[simp] def assignment : Var n s → Bool
  | .type g op => K.type g = op
  | .wire g i a => K.arg g i = a
  | .arg α g i => (K.arg g i).value α (K.val α)
  | .val α g => K.val α g

/-- The intended meaning of the variables of the 4-CNF. -/
def splitAssignment : Var n s ⊕ Fin s × Fin 2 × ℕ → Bool
  | .inl z => K.assignment z
  | .inr (g, i, j) => K.arg g i ∈ (nodesBefore n g).take j

end Description

theorem circuitFormula_local {C : Clause (Var n s)} (mem : C ∈ circuitFormula s f) :
    ∃ α g, ∀ K : Description n s, K.RightAt f α g → C.Holds K.assignment := by
  simp only [circuitFormula, mem_forAll, List.mem_append, List.mem_flatMap] at mem
  obtain ⟨g, (mem | ⟨i, mem⟩) | ⟨α, (⟨i, a, -, mem⟩ | ⟨op, -, mem⟩) | mem⟩⟩ := mem
  · refine ⟨fun _ => false, g, fun K _ => holds_exactlyOne.2 ⟨_, List.mem_map_of_mem (K.type g).mem_all, ?_⟩ C mem⟩
    exact List.forall_mem_map.2 fun op _ => by simp [eq_comm]
  · refine ⟨fun _ => false, g, fun K _ =>
      holds_exactlyOne.2 ⟨_, List.mem_map_of_mem (mem_nodesBefore.2 (K.acyclic g i)), ?_⟩ C mem⟩
    exact List.forall_mem_map.2 fun a _ => by simp [eq_comm]
  · refine ⟨α, g, fun K _ => holds_whenever.2 (fun wired => holds_equalsNode.2 ?_) C mem⟩
    obtain rfl : K.arg g i = a := of_decide_eq_true wired
    rfl
  · refine ⟨α, g, fun K right => holds_whenever.2 (fun typed => holds_gateClauses.2 ?_) C mem⟩
    obtain rfl : K.type g = op := of_decide_eq_true typed
    exact right.1
  · obtain ⟨last, rfl⟩ : g.val + 1 = s ∧ C = [(.val α g, f α)] := by simpa using mem
    exact ⟨α, g, fun K right => Clause.holds_cons.2 (.inl (right.2 last))⟩

theorem Description.satisfiable (K : Description n s) (right : ∀ α g, K.RightAt f α g) : (circuitFormula s f).Satisfiable :=
  ⟨K.assignment, fun _ mem => let ⟨α, g, holds⟩ := circuitFormula_local mem; holds K (right α g)⟩

/-- The clauses of Circuit_s(f) about the shape of the circuit, and about its values on the inputs `α k`. -/
def formulaOn {I : Type} [Fintype I] (α : I → Input n) (s : ℕ) (f : Input n → Bool) : CNF (Var n s) := forAll fun g : Fin s =>
  exactlyOne (Op.all.map (.type g)) ++ (forAll fun i => exactlyOne ((nodesBefore n g).map (.wire g i))) ++ forAll fun k =>
    (forAll fun i => (nodesBefore n g).flatMap fun a => whenever (.wire g i a) (equalsNode (.arg (α k) g i) (α k) a)) ++
    (Op.all.flatMap fun op => whenever (.type g op) (gateClauses (.val (α k) g) (.arg (α k) g 0) (.arg (α k) g 1) op)) ++
    if g.val + 1 = s then [[(.val (α k) g, f (α k))]] else []

theorem formulaOn_id : formulaOn id s f = circuitFormula s f := rfl

/-- Conversely, an assignment that satisfies the clauses for some inputs describes a circuit that is right on them. -/
theorem description_of_satisfiable {I : Type} [Fintype I] {α : I → Input n} (satisfiable : (formulaOn α s f).Satisfiable) :
    ∃ K : Description n s, ∀ k g, K.RightAt f (α k) g := by
  obtain ⟨x, holds⟩ := satisfiable
  simp only [CNF.Holds, formulaOn, mem_forAll, List.mem_append, List.mem_flatMap] at holds
  have types (g) : ∃ op, x (.type g op) = true := by
    obtain ⟨z, mem, one⟩ := holds_exactlyOne.1 fun C h => holds C ⟨g, .inl (.inl h)⟩
    obtain ⟨op, -, rfl⟩ := List.mem_map.1 mem
    exact ⟨op, (one _ mem).2 rfl⟩
  have args (g i) : ∃ a ∈ nodesBefore n g, x (.wire g i a) = true := by
    obtain ⟨z, mem, one⟩ := holds_exactlyOne.1 fun C h => holds C ⟨g, .inl (.inr ⟨i, h⟩)⟩
    obtain ⟨a, before, rfl⟩ := List.mem_map.1 mem
    exact ⟨a, before, (one _ mem).2 rfl⟩
  choose type typed using types
  choose arg before wired using args
  refine ⟨⟨⟨type, arg, fun g i => mem_nodesBefore.1 (before g i)⟩, fun α g => x (.val α g)⟩, fun k g => ⟨?_, fun last => ?_⟩⟩
  · have value (i) := holds_equalsNode.1 <|
      holds_whenever.1 (fun C h => holds C ⟨g, .inr ⟨k, .inl (.inl ⟨i, _, before g i, h⟩)⟩⟩) (wired g i)
    have gate := holds_gateClauses.1 <|
      holds_whenever.1 (fun C h => holds C ⟨g, .inr ⟨k, .inl (.inr ⟨_, (type g).mem_all, h⟩)⟩⟩) (typed g)
    rwa [value 0, value 1] at gate
  · simpa using holds [(.val (α k) g, f (α k))] ⟨g, .inr ⟨k, .inr (by simp [last])⟩⟩

theorem splitFormula_local {C} (mem : C ∈ splitFormula s f) :
    ∃ α g, ∀ K : Description n s, K.RightAt f α g → Clause.Holds C K.splitAssignment := by
  simp only [splitFormula, mem_forAll, List.mem_append, List.mem_map, List.mem_filter, List.mem_cons, List.not_mem_nil,
    or_false] at mem
  obtain ⟨C, ⟨mem, -⟩, rfl⟩ | ⟨g, i, mem⟩ := mem
  · obtain ⟨α, g, holds⟩ := circuitFormula_local mem
    exact ⟨α, g, fun K right => let ⟨_, hl, e⟩ := holds K right; ⟨_, List.mem_map_of_mem hl, e⟩⟩
  refine ⟨fun _ => false, g, fun K _ => ?_⟩
  obtain (rfl | rfl) | ⟨j, mem⟩ := mem
  · simp [Clause.holds_cons, Description.splitAssignment]
  · simp [Clause.holds_cons, Description.splitAssignment, mem_nodesBefore.2 (K.acyclic g i)]
  · refine holds_gateClauses.2 ?_ C mem
    simp only [Description.splitAssignment, List.take_succ_eq_append_getElem j.isLt, List.mem_append]
    simp

end CircuitBounds
