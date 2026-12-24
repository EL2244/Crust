import Superquadratic.UpperBounds.Imitation
/-!
# Names for a list of formulas

The name of a formula is defined by the names of its immediate subformulas, so each definition has constant size. A subformula
that is not in the list is treated as a variable.
-/
namespace Superquadratic.UpperBounds
open ProofSystems.Frege

/-- The goal, and the formulas that get a name. -/
structure Naming where
  goal : Formula ℕ
  named : List (Formula ℕ)

namespace Naming
variable (ν : Naming)

/-- The names are numbered beyond the variables of the goal. -/
def number (C : Formula ℕ) : ℕ := ν.goal.vars.sum + 1 + ν.named.idxOf C

abbrev name (C : Formula ℕ) : Formula ℕ := .var (ν.number C)

/-- What the name of a formula stands for. Variables outside the goal do not matter, and are kept clear of the names. -/
def body : Formula ℕ → Formula ℕ
  | .var v => .var (min v ν.goal.vars.sum)
  | .const a => .const a
  | .not A => ∼(ν.name A)
  | .and A B => ν.name A ⋏ ν.name B
  | .or A B => ν.name A ⋎ ν.name B
  | .imp A B => ν.name A ⇒ ν.name B

def definition (C : Formula ℕ) : Formula ℕ := ν.name C ⇔ ν.body C

theorem size_definition_le (C : Formula ℕ) : (ν.definition C).size ≤ 13 := by
  cases C <;> simp [definition, body, size_iff, Formula.size]

/-- The extension rule introduces all the names, in order of size. -/
theorem exists_definitions (F : System) : ∃ lines, ExtendedDerivation F ν.goal lines ∧
    (∀ C ∈ ν.named, plain (ν.definition C) ∈ lines) ∧ proofSize lines ≤ ν.named.length * 52 := by
  obtain ⟨l, perm, sorted⟩ : ∃ l : List (Formula ℕ), l.Perm ν.named.dedup ∧ l.Pairwise fun C C' => C'.size ≤ C.size :=
    ⟨_, List.mergeSort_perm _ fun C C' => C'.size ≤ C.size,
      (List.pairwise_mergeSort (by simp; omega) (by simp; omega) _).imp of_decide_eq_true⟩
  have mem {C} : C ∈ l ↔ C ∈ ν.named := perm.mem_iff.trans List.mem_dedup
  refine ⟨l.map fun C => plain (ν.definition C), ?_, fun C hC => List.mem_map_of_mem (mem.2 hC), ?_⟩
  swap
  · refine (proofSize_le (s := 52) (List.forall_mem_map.2 fun C _ => ?_)).trans (Nat.mul_le_mul_right _ ?_)
    · exact (size_plain_le _).trans (Nat.mul_le_mul_left 4 (ν.size_definition_le C))
    · rw [List.length_map, perm.length_eq]; exact (List.dedup_sublist _).length_le
  replace sorted := sorted.and (perm.nodup_iff.2 (List.nodup_dedup _))
  replace mem : ∀ C ∈ l, C ∈ ν.named := fun _ => mem.1
  clear perm
  induction sorted with
  | nil => exact .nil
  | @cons C l later _ ih =>
    rw [List.forall_mem_cons] at mem
    have distinct C' (h : ν.number C = ν.number C') : C = C' := (List.idxOf_inj mem.1).1 (Nat.add_left_cancel h)
    have beyond : ν.goal.vars.sum < ν.number C := by unfold number; omega
    have fresh C' (h : C'.size ≤ C.size) : ν.number C ∉ (plain (ν.body C')).vars := by
      clear ih later mem
      rcases C' with _ | (_ | _) | _ | _ | _ | _ <;> simp [body, plain, respell, Formula.vars, Formula.size] at h ⊢ <;> grind
    refine .name (ν.number C) (plain (ν.body C)) (ih mem.2) ?_
    simp only [List.forall_mem_cons, List.forall_mem_map]
    refine ⟨fun h => beyond.not_ge (List.single_le_sum (by simp) _ h), fresh C le_rfl, fun C' hC' => ?_⟩
    have := fresh C' (later C' hC').1
    have := mt (distinct C') (later C' hC').2
    show ν.number C ∉ (ν.name C' ⇔ plain (ν.body C')).vars
    simp [iff, Formula.vars, *]

end Naming
end Superquadratic.UpperBounds
