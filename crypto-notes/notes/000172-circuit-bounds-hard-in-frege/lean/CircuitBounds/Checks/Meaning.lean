import CircuitBounds.Seeded.Descriptions
import Shared.Complexity.Boolean.Basic
/-!
# The formula means what it should

It is satisfiable exactly if `f` has a circuit with at most `s` gates, by the shared library's definition of circuits. So is the
4-CNF.
-/
noncomputable section
namespace CircuitBounds
open ProofSystems
open Complexity (GateSet InSize Source)
variable {n s : ℕ} {f : Input n → Bool}

/-! ## Circuit_s(f) -/

theorem satisfiable_iff_description : (circuitFormula s f).Satisfiable ↔ ∃ K : Description n s, ∀ α g, K.RightAt f α g :=
  ⟨fun h => description_of_satisfiable (formulaOn_id ▸ h), fun ⟨K, right⟩ => K.satisfiable right⟩

/-- The gates ¬, ∧ and ∨, as a gate set of the shared library. -/
def notAndOr : GateSet := fun gate => ∃ op : Op, gate = ⟨2, fun x => op.apply (x 0) (x 1)⟩

theorem Description.inSize (K : Description n s) (pos : 0 < s) (right : ∀ α g, K.RightAt f α g) : InSize notAndOr f s := by
  let source : Node n s → Source (Fin n) s | .const b => .const b | .input j => .input j | .gate g => .gate g
  let C : Complexity.Circuit (Fin n) Unit :=
    { size := s
      gate g := ⟨2, fun x => (K.type g).apply (x 0) (x 1)⟩
      arg g i := source (K.arg g i)
      out _ := .gate ⟨s - 1, by omega⟩
      acyclic g i a e := K.acyclic g i a (by cases h : K.arg g i <;> rw [h] at e <;> cases e; rfl) }
  have values (α) : ∀ g, C.value α g = K.val α g := C.gate_induction fun g earlier => by
    have wire (i : Fin 2) : C.wire α (source (K.arg g i)) = (K.arg g i).value α (K.val α) := by
      cases h : K.arg g i
      exacts [rfl, rfl, earlier i _ (congrArg source h)]
    rw [C.value_eq, (right α g).1, ← wire, ← wire]
  refine ⟨C, fun g => ⟨K.type g, rfl⟩, le_rfl, funext fun α => funext fun _ => ?_⟩
  exact (C.eval_eq α _).trans ((values α _).trans ((right α _).2 (Nat.sub_add_cancel pos)))

theorem exists_description (h : InSize notAndOr f s) : ∃ K : Description n s, ∀ α g, K.RightAt f α g := by
  obtain ⟨C, gates, fits, computes⟩ := h
  let node : Source (Fin n) C.size → Node n s | .const b => .const b | .input j => .input j | .gate g => .gate (g.castLE fits)
  -- The wire of C that a gate of the formula stands for. The spare gates repeat the output.
  let wireAt (out : Source (Fin n) C.size) (g : Fin s) : Source (Fin n) C.size := match out with
    | .gate j => .gate ⟨min g j, by omega⟩
    | w => w
  have gate (out g) : ∃ (op : Op) (arg : Fin 2 → Node n s), (∀ i a, arg i = .gate a → a < g) ∧ ∀ α, C.wire α (wireAt out g) =
      op.apply ((arg 0).value α (C.wire α ∘ wireAt out)) ((arg 1).value α (C.wire α ∘ wireAt out)) := by
    rcases out with j | b | j
    · exact ⟨.or, fun _ => .input j, nofun, fun α => (Bool.or_self _).symm⟩
    · exact ⟨.or, fun _ => .const b, nofun, fun α => (Bool.or_self _).symm⟩
    have unpack : ∀ gate, notAndOr gate → ∃ (op : Op) (e : Fin 2 → _), ∀ x, gate.fn x = op.apply (x (e 0)) (x (e 1)) := by
      rintro _ ⟨op, rfl⟩
      exact ⟨op, id, fun _ => rfl⟩
    let l : Fin C.size := ⟨min g j, by omega⟩
    obtain ⟨op, e, applies⟩ := unpack _ (gates l)
    have earlier (i a) (h : C.arg l (e i) = .gate a) : a.val < min g.val j.val := C.acyclic l _ a h
    have value (α i) : (node (C.arg l (e i))).value α (C.wire α ∘ wireAt (.gate j)) = C.wire α (C.arg l (e i)) := by
      rcases h : C.arg l (e i) with _ | _ | a
      exacts [rfl, rfl, congrArg (C.value α) (Fin.ext (min_eq_left ((earlier i a h).le.trans (min_le_right _ _))))]
    refine ⟨op, fun i => node (C.arg l (e i)), fun i a h => ?_, fun α => ?_⟩
    · dsimp only at h
      cases h' : C.arg l (e i) <;> rw [h'] at h <;> cases h
      exact (earlier i _ h').trans_le (min_le_left _ _)
    · rw [value, value]
      exact (C.value_eq α l).trans (applies _)
  choose type arg acyclic correct using gate (C.out ())
  refine ⟨⟨⟨type, arg, acyclic⟩, fun α => C.wire α ∘ wireAt (C.out ())⟩, fun α g => ⟨correct g α, fun last => ?_⟩⟩
  have output : wireAt (C.out ()) g = C.out () := by
    rcases C.out () with _ | _ | j
    exacts [rfl, rfl, congrArg Source.gate (Fin.ext (min_eq_right (show j.val ≤ g.val by omega)))]
  exact (congrArg (C.wire α) output).trans ((C.eval_eq α ()).symm.trans (congrFun (congrFun computes α) ()))

/-- **Circuit_s(f) is satisfiable if and only if a circuit with at most `s` gates ¬, ∧, ∨ computes `f`.** -/
theorem circuitFormula_satisfiable_iff (pos : 0 < s) : (circuitFormula s f).Satisfiable ↔ InSize notAndOr f s :=
  satisfiable_iff_description.trans ⟨fun ⟨K, right⟩ => K.inSize pos right, exists_description⟩

/-! ## The 4-CNF -/

theorem splitFormula_width : (splitFormula s f).WidthAtMost 4 := by
  intro C mem
  simp only [splitFormula, mem_forAll, List.mem_append, List.mem_map, List.mem_filter, List.mem_cons, List.not_mem_nil,
    or_false] at mem
  obtain ⟨C, ⟨-, short⟩, rfl⟩ | ⟨g, i, (rfl | rfl) | ⟨j, mem⟩⟩ := mem
  exacts [by simpa using short, by simp, by simp, Nat.le_succ_of_le (length_le_of_mem_gateClauses C mem)]

theorem splitFormula_satisfiable_iff : (splitFormula s f).Satisfiable ↔ (circuitFormula s f).Satisfiable := by
  constructor
  · rintro ⟨x, holds⟩
    simp only [CNF.Holds, splitFormula, mem_forAll, List.mem_append] at holds
    refine ⟨x ∘ .inl, fun C mem => ?_⟩
    obtain short | ⟨g, i, rfl⟩ := short_or_wires mem
    · obtain ⟨_, hl, e⟩ := holds _ (.inl (List.mem_map_of_mem (List.mem_filter.2 ⟨mem, decide_eq_true short⟩)))
      obtain ⟨l, literal, rfl⟩ := List.mem_map.1 hl
      exact ⟨l, literal, e⟩
    -- If no wire were chosen, all extension variables would be false.
    by_contra none
    have ends (C mem) := holds C (.inr ⟨g, i, .inl mem⟩)
    simp only [List.forall_mem_cons, Clause.holds_cons, Clause.not_holds_nil, or_false] at ends
    have allFalse (j) (le : j ≤ (nodesBefore n g).length) : x (.inr (g, i, j)) = false := by
      induction j with
      | zero => exact ends.1
      | succ j ih =>
        rw [holds_gateClauses.1 fun C h => holds C (.inr ⟨g, i, .inr ⟨⟨j, le⟩, h⟩⟩), ih (by omega)]
        exact Bool.eq_false_iff.2 fun e => none ⟨_, List.mem_map_of_mem (List.mem_map_of_mem (List.getElem_mem le)), e⟩
    exact Bool.false_ne_true ((allFalse _ le_rfl).symm.trans ends.2.1)
  · rw [satisfiable_iff_description]
    exact fun ⟨K, right⟩ => ⟨K.splitAssignment, fun C mem => let ⟨α, g, holds⟩ := splitFormula_local mem; holds K (right α g)⟩

end CircuitBounds
