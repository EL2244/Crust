import RandomFrege.Definitions
import RandomFrege.Search
import RandomFrege.Reduction.Disjuncts
/-!
# The circuit of a refutation (Section 8.4, Step 1)

There is one wide gate for each distinct subformula with a binary connective, which is the OR of its disjuncts, and a
top gate, which asks whether any line is false.
-/
noncomputable section
namespace RandomFrege
open Finset ProofSystems ProofSystems.Frege

/-- A refutation of depth `d` in its natural order, with only the first occurrence of each line. -/
structure OrderedRefutation (F : System) (d : ℕ) (Φ : CNF ℕ) where
  lines : List (Formula ℕ)
  nodup : lines.Nodup
  justified : ∀ (i : ℕ) A, lines[i]? = some A →
    ∃ premises, F.Infers (fun A => ∃ C ∈ Φ, A.IsClause C) premises A ∧ ∀ B ∈ premises, ∃ j < i, lines[j]? = some B
  ends : .const false ∈ lines
  shallow : ∀ A ∈ lines, A.alternations ≤ d

variable {F : System} {d : ℕ} {Φ : CNF ℕ}

/-- The distinct subformulas. -/
def OrderedRefutation.formulas (P : OrderedRefutation F d Φ) : Finset (Formula ℕ) :=
  (P.lines.flatMap Formula.subformulas).toFinset

theorem exists_order {Line : Type} {Infers : List Line → Line → Prop} {lines : List Line} (h : Derivation Infers lines) :
    ∃ order : List Line, order.Nodup ∧ (∀ A, A ∈ order ↔ A ∈ lines) ∧
      ∀ (i : ℕ) A, order[i]? = some A → ∃ premises, Infers premises A ∧ ∀ B ∈ premises, ∃ j < i, order[j]? = some B := by
  induction h with
  | nil => exact ⟨[], by simp⟩
  | @cons earlier premises line _ infers sub ih =>
    obtain ⟨order, nodup, same, justified⟩ := ih
    by_cases old : line ∈ order
    · exact ⟨order, nodup, by grind, justified⟩
    refine ⟨order ++ [line], by grind, by grind, fun i A hA => ?_⟩
    obtain lt | ge := lt_or_ge i order.length
    · obtain ⟨ps, infers, before⟩ := justified i A (by rwa [List.getElem?_append_left lt] at hA)
      exact ⟨ps, infers, fun B hB => (before B hB).imp fun j h =>
        ⟨h.1, (List.getElem?_append_left (h.1.trans lt)).trans h.2⟩⟩
    · obtain rfl : A = line := by grind
      refine ⟨premises, infers, fun B hB => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((same B).2 (sub hB))
      exact ⟨j, by omega, by simp [List.getElem?_append_left hj]⟩

theorem RefutesInDepth.exists_ordered {lines : List (Formula ℕ)} (h : RefutesInDepth F d Φ lines) :
    ∃ P : OrderedRefutation F d Φ, #P.formulas ≤ distinctSubformulas lines := by
  obtain ⟨order, nodup, same, justified⟩ := exists_order h.1.1
  refine ⟨⟨order, nodup, justified, (same _).2 h.1.2, fun A hA => h.2 A ((same A).1 hA)⟩,
    (card_le_card fun A => ?_).trans (List.toFinset_card_le _)⟩
  simp [OrderedRefutation.formulas, same]

namespace OrderedRefutation
variable (P : OrderedRefutation F d Φ) {A B : Formula ℕ}

theorem mem_formulas : B ∈ P.formulas ↔ ∃ A ∈ P.lines, B ∈ A.subformulas := by simp [formulas]

theorem line_mem (h : A ∈ P.lines) : A ∈ P.formulas := P.mem_formulas.2 ⟨A, h, A.mem_subformulas_self⟩

theorem subformula_mem (h : A ∈ P.formulas) (sub : B ∈ A.subformulas) : B ∈ P.formulas :=
  P.mem_formulas.2 ((P.mem_formulas.1 h).imp fun _ => And.imp_right (Formula.subformulas_subset · sub))

/-- The subformulas that get a gate. The gate of `A` computes `A` if it is a disjunction or an implication, and `¬A` if
it is a conjunction. -/
def binary : Finset (Formula ℕ) := {A ∈ P.formulas | A.isOr ∨ A.isAnd}

/-- The top gate is `none`. -/
abbrev Gate := Option P.binary

/-- The wire `⟨A⟩` of a subformula, or its negation. The variables that do not belong to `Φ` are set to `0`. -/
def wire : Formula ℕ → Bool → Wire Φ.vars P.Gate
  | .var v, sign => if h : v ∈ Φ.vars then .var ⟨v, h⟩ sign else .const (!sign)
  | .const b, sign => .const (b == sign)
  | .not A, sign => wire A (!sign)
  | A, sign => if h : A ∈ P.binary then .gate (some ⟨A, h⟩) (sign == A.isOr) else .const (!sign)

/-- The wires of the distinct disjuncts. -/
def disjWires (A : Formula ℕ) (sign : Bool) : List (Wire Φ.vars P.Gate) :=
  (disj A sign).toFinset.toList.map fun p => P.wire p.1 p.2

def rank (g : P.Gate) : ℕ := g.elim (d + 1) (·.1.alternations)

theorem level_wire (A : Formula ℕ) (sign : Bool) : (P.wire A sign).level P.rank ≤ A.alternations + 1 := by
  fun_induction P.wire A sign <;> simp_all [Wire.level, rank, alternations_not]

/-- The circuit of the refutation, before its gates are split into trees. -/
def circuit : OrCircuit Φ.vars P.Gate where
  inputs
    | none => P.lines.map (P.wire · false)
    | some A => P.disjWires A A.1.isOr
  rank := P.rank
  below
    | none => List.forall_mem_map.2 fun A hA => (P.level_wire ..).trans (Nat.succ_le_succ (P.shallow A hA))
    | some ⟨A, hA⟩ => List.forall_mem_map.2 fun p hp => (P.level_wire ..).trans <| by
      have isOr : (A.pushNot A.isOr).isOr = true := by
        have := (mem_filter.1 hA).2
        cases A <;> first | rfl | simp [Formula.isOr, Formula.isAnd] at this
      have := alternations_disj_lt (List.mem_toFinset.1 (mem_toList.1 hp))
      rwa [ite_eq_left isOr, depth_pushNot] at this

theorem bounded {N : ℕ} (few : #P.formulas ≤ N) : P.circuit.Bounded (N + 1) (N * 2) (d + 2) where
  size := by simpa using (card_le_card (filter_subset ..) : #P.binary ≤ _).trans few
  fanIn
    | none => by
      have := card_le_card fun A (hA : A ∈ P.lines.toFinset) => P.line_mem (List.mem_toFinset.1 hA)
      rw [List.toFinset_card_of_nodup P.nodup] at this
      simp only [circuit, List.length_map]
      omega
    | some A => by
      have := card_le_card (s := (disj A.1 A.1.isOr).toFinset) (t := P.formulas ×ˢ univ) fun p hp =>
        mem_product.2 ⟨P.subformula_mem (mem_filter.1 A.2).1 (mem_subformulas_of_mem_disj (List.mem_toFinset.1 hp)),
          mem_univ _⟩
      rw [card_product, card_univ, Fintype.card_bool] at this
      simp only [circuit, disjWires, List.length_map, length_toList]
      omega
  levels
    | none => Nat.lt_succ_self _
    | some A => by
      obtain ⟨B, line, sub⟩ := P.mem_formulas.1 (mem_filter.1 A.2).1
      exact ((alternations_le_of_mem_subformulas sub).trans (P.shallow B line)).trans_lt (by omega)

/-- What a labeling claims that the value of `A` is. -/
def claimed (ℓ : Labeling Φ.vars P.Gate) (A : Formula ℕ) : Bool := ℓ.value (P.wire A true)

theorem value_wire (ℓ : Labeling Φ.vars P.Gate) (A : Formula ℕ) (sign : Bool) :
    ℓ.value (P.wire A sign) = true ↔ P.claimed ℓ A = sign := by
  have negated : ℓ.value (P.wire A false) = !ℓ.value (P.wire A true) := by
    induction A with
    | not A ih => simp [wire, ih]
    | const b => cases b <;> rfl
    | _ => simp only [wire]; split <;> simp [Labeling.value, Formula.isOr]
  cases sign <;> simp [claimed, negated]

/-- A subformula is either its own only disjunct, or the wide OR of its disjuncts. -/
theorem wire_cases (h : A ∈ P.formulas) (sign : Bool) : (∃ p, disj A sign = [p] ∧ P.wire p.1 p.2 = P.wire A sign) ∨
    ∃ g, P.wire A sign = .gate g true ∧ P.circuit.inputs g = P.disjWires A sign := by
  induction A generalizing sign with
  | var | const => exact .inl ⟨(_, sign), rfl, rfl⟩
  | not A ih => exact ih (P.subformula_mem h (List.mem_cons_of_mem _ A.mem_subformulas_self)) (!sign)
  | and | or | imp =>
    have binary := show _ ∈ P.binary from mem_filter.2 ⟨h, by simp [Formula.isOr, Formula.isAnd]⟩
    cases sign <;> first | exact .inl ⟨(_, _), rfl, rfl⟩ | exact .inr ⟨some ⟨_, binary⟩, dite_eq_left binary, rfl⟩

end OrderedRefutation
end RandomFrege
