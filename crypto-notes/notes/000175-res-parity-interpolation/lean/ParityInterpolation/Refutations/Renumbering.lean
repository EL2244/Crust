import ParityInterpolation.Refutations.Game
import Shared.ProofSystems.Expansion.Basic

/-!
# Numbering the variables

Whatever their names, the variables can be numbered by their places in a list that begins with the shared ones. A refutation
stays a refutation, and a solution stays a solution.
-/

namespace ParityInterpolation

open Finset ProofSystems

variable {V W : Type}

/-- Each line of a refutation may be replaced by one that says the same about the variables `σ v`. -/
theorem refutation_map {Φ lines : List (LinearClause V)} {Ψ : List (LinearClause W)} {f : LinearClause V → LinearClause W}
    (h : ParityResolution.Refutation Φ lines) (σ : V → W) (same : ∀ C ∈ lines, ∀ a, (f C).Holds a ↔ C.Holds (a ∘ σ))
    (empty : f [] = []) (axioms : ∀ C ∈ lines, C ∈ Φ → f C ∈ Ψ) : ParityResolution.Refutation Ψ (lines.map f) := by
  refine ⟨?_, List.mem_map.2 ⟨[], h.2, empty⟩⟩
  replace h := h.1
  induction h with
  | nil => exact .nil
  | cons _ infers premises ih =>
    rw [List.forall_mem_cons] at same axioms
    refine (ih same.2 axioms.2).cons ?_ (List.map_subset f premises)
    obtain clause | follows := infers
    · exact .clause (axioms.1 clause)
    refine .implied fun a => ?_
    rw [same.1, same.2 _ (premises (.head _)), same.2 _ (premises (.tail _ (.head _)))]
    exact follows _

variable [DecidableEq V]

/-- Each variable is replaced by its place in `names`. Those that are not listed all get the next number. -/
def renumber (names : List V) (C : LinearClause V) : LinearClause ℕ := C.map fun e => (e.1.map (names.idxOf ·), e.2)

/-- The dispute about `A` and `B`, with the variables numbered by their places in `names`. -/
def numbered (names : List V) (A B : CNF V) (lines : List (LinearClause V)) (x : List Bool) : Dispute :=
  ⟨A.toLinear.map (renumber names), B.toLinear.map (renumber names), lines.map (renumber names), x⟩

variable {names xs rest : List V} {A B : CNF V} {lines : List (LinearClause V)}

theorem mem_variablesOf_toLinear {v : V} : v ∈ variablesOf A.toLinear ↔ v ∈ A.vars := by
  simp only [variablesOf, CNF.toLinear, Clause.toLinear, List.flatMap_map, List.mem_flatMap, List.mem_singleton, CNF.mem_vars,
    Clause.vars, List.mem_toFinset, List.mem_map, eq_comm]

theorem variablesOf_renumber : variablesOf (lines.map (renumber names)) = (variablesOf lines).map (names.idxOf ·) := by
  simp only [variablesOf, renumber, List.flatMap_map, List.map_flatMap]

theorem holds_renumber {C : LinearClause V} {a : ℕ → Bool} : (renumber names C).Holds a ↔ C.Holds (a ∘ (names.idxOf ·)) := by
  have value (h : List V) : parity a (h.map (names.idxOf ·)) = parity (a ∘ (names.idxOf ·)) h := by
    induction h <;> simp [parity, *]
  rw [← not_iff_not, not_holds_iff, not_holds_iff, renumber, List.forall_mem_map]
  simp only [value]

/-- A refutation stays a refutation, if the list has all the variables and its first part `xs` has the shared ones. -/
theorem numbered_valid {x : List Bool} (listed : ∀ v ∈ A.vars ∪ B.vars, v ∈ xs ++ rest) (shared : ∀ v ∈ A.vars ∩ B.vars, v ∈ xs)
    (refutation : ParityResolution.Refutation (CNF.toLinear (A ++ B)) lines) (length : x.length = xs.length) :
    (numbered (xs ++ rest) A B lines x).Valid where
  shared := by
    simp only [numbered, variablesOf_renumber, List.mem_map, mem_variablesOf_toLinear]
    rintro _ ⟨v, inA, rfl⟩ ⟨w, inB, eq⟩
    obtain rfl := (List.idxOf_inj (listed w (mem_union_right _ inB))).1 eq
    have early := shared w (mem_inter.2 ⟨inA, inB⟩)
    rwa [List.idxOf_append_of_mem early, length, List.idxOf_lt_length_iff]
  refutation := refutation_map refutation _ (fun _ _ _ => holds_renumber) rfl fun C _ hC => by
    simpa only [numbered, CNF.toLinear, List.map_append] using List.mem_map_of_mem (f := renumber (xs ++ rest)) hC

/-- A solution stays a solution. -/
theorem numbered_honest {b : Bool} {a : V → Bool} (listed : ∀ v ∈ A.vars ∪ B.vars, v ∈ xs ++ rest)
    (solution : (if b then A else B).Holds a) : (numbered (xs ++ rest) A B lines (xs.map a)).Honest b := by
  have solves {Φ : CNF V} (sub : Φ.vars ⊆ A.vars ∪ B.vars) (solution : Φ.Holds a) :
      ∀ C ∈ Φ.toLinear.map (renumber (xs ++ rest)), C.Holds fun i => ((xs ++ rest).map a).getD i false := by
    refine List.forall_mem_map.2 <| List.forall_mem_map.2 fun C hC => holds_renumber.2 <| Clause.holds_toLinear.2 ?_
    obtain ⟨l, hl, value⟩ := solution C hC
    have known := List.getElem?_idxOf (listed l.1 (sub (CNF.mem_vars.2 ⟨C, hC, Clause.mem_vars.2 ⟨l.2, hl⟩⟩)))
    exact ⟨l, hl, by rwa [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_map, known]⟩
  refine ⟨fun i => ((xs ++ rest).map a).getD i false, fun i hi => ?_, ?_⟩
  · rw [List.map_append]
    exact List.getD_append _ _ _ _ hi
  cases b
  exacts [solves subset_union_right solution, solves subset_union_left solution]

end ParityInterpolation
