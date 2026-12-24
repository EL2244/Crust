import Mathlib
import Shared.ProofSystems.Frege.Depth
import Superquadratic.Tautologies.Parentheses
/-!
# Tseitin's encoding is correct

It turns unsatisfiable constraints into a 3-DNF tautology of logarithmic depth that is larger by a constant factor.
-/
namespace Superquadratic
open ProofSystems.Frege
variable {V : Type} {A C : Formula V}

theorem size_le_of_mem_subformulas (h : A ∈ C.subformulas) : A.size ≤ C.size := by
  induction C <;> simp only [Formula.subformulas] at h <;> grind [Formula.size]

theorem vars_subset_of_mem_subformulas (h : A ∈ C.subformulas) : A.vars ⊆ C.vars := by
  intro v hv
  induction C <;> simp only [Formula.subformulas] at h <;> grind [Formula.vars]

variable [DecidableEq V] (cs : List (Formula V))

/-- The literal that says that the variable of the subformula A has the value a. -/
def hasValue (A : Formula V) (a : Bool) : Formula ℕ := .literal ((cs.flatMap Formula.subformulas).idxOf A, a)

/-- The terms of the encoding. -/
def violations : List (Formula ℕ) :=
  cs.map (hasValue cs · false) ++ (cs.flatMap Formula.subformulas).flatMap (faults (hasValue cs))

theorem tseitin_eq : tseitin cs = balancedOr (violations cs) := rfl

variable {cs} {D : Formula ℕ}

theorem mem_violations : D ∈ violations cs ↔
    ∃ C ∈ cs, hasValue cs C false = D ∨ ∃ A ∈ C.subformulas, D ∈ faults (hasValue cs) A := by
  simp only [violations, List.mem_append, List.mem_map, List.mem_flatMap]
  grind

/-! ## Shape and size -/

/-- A conjunction of one, two or three literals. -/
inductive ShortTerm : Formula ℕ → Prop
  | one (l₁) : ShortTerm (.literal l₁)
  | two (l₁ l₂) : ShortTerm (.literal l₁ ⋏ .literal l₂)
  | three (l₁ l₂ l₃) : ShortTerm (.literal l₁ ⋏ .literal l₂ ⋏ .literal l₃)

theorem shortTerm_of_mem_violations (h : D ∈ violations cs) : ShortTerm D := by
  obtain ⟨C, -, rfl | ⟨A, -, h⟩⟩ := mem_violations.1 h
  · exact .one _
  · revert D
    cases A <;> simp [faults, hasValue, ShortTerm.one, ShortTerm.two, ShortTerm.three] <;> grind [ShortTerm]

theorem ShortTerm.disjuncts (h : ShortTerm D) : D.disjuncts = [D] := by cases h <;> simp [Formula.disjuncts]

theorem ShortTerm.size_le (h : ShortTerm D) : D.size ≤ 8 := by
  have := Formula.size_literal_le (V := ℕ)
  cases h <;> grind [Formula.size]

theorem ShortTerm.nesting_le (h : ShortTerm D) : nesting D ≤ 3 := by
  have : ∀ l : ℕ × Bool, nesting (.literal l) ≤ 1 := by rintro ⟨v, _ | _⟩ <;> simp [Formula.literal, nesting]
  cases h <;> grind [nesting]

theorem disjuncts_tseitin (h : cs ≠ []) : (tseitin cs).disjuncts = violations cs := by
  rw [tseitin_eq, disjuncts_balancedOr (by simp [violations, h]),
    List.flatMap_congr fun D h => (shortTerm_of_mem_violations h).disjuncts, List.flatMap_singleton']

theorem is3DNF_tseitin (h : cs ≠ []) : Is3DNF (tseitin cs) := by
  have literal : ∀ l : ℕ × Bool, conjuncts (.literal l) = [.literal l] := by rintro ⟨v, _ | _⟩ <;> rfl
  rw [Is3DNF, terms, disjuncts_tseitin h, List.forall_mem_map]
  intro D hD
  cases shortTerm_of_mem_violations hD <;> simp [conjuncts, literal, -Prod.exists]

theorem length_violations_le_size (h : cs ≠ []) : (violations cs).length ≤ (tseitin cs).size := by
  rw [← disjuncts_tseitin h]
  induction tseitin cs <;> simp [Formula.disjuncts, Formula.size]
  omega

theorem length_le_size_tseitin (h : cs ≠ []) : cs.length ≤ (tseitin cs).size :=
  le_trans (by simp [violations]) (length_violations_le_size h)

theorem nesting_tseitin_le (h : cs ≠ []) : nesting (tseitin cs) ≤ Nat.log 2 (tseitin cs).size + 4 := by
  have := nesting_balancedOr_le (l := violations cs) (by simp [violations, h])
    fun D h => (shortTerm_of_mem_violations h).nesting_le
  have := Nat.log_mono_right (b := 2) (length_violations_le_size h)
  rw [← tseitin_eq] at *
  omega

theorem size_tseitin_le (h : cs ≠ []) : (tseitin cs).size ≤ 45 * proofSize cs := by
  have names : (cs.flatMap Formula.subformulas).length = proofSize cs := by
    simp [Formula.length_subformulas, proofSize]
  have faults : ((cs.flatMap Formula.subformulas).flatMap (faults (hasValue cs))).length ≤ proofSize cs * 4 := by
    rw [List.length_flatMap, ← names]
    refine (List.sum_le_length_nsmul _ 4 (List.forall_mem_map.2 fun A _ => ?_)).trans (by simp)
    cases A <;> simp [faults]
  have terms : (violations cs).length ≤ 5 * proofSize cs := by
    have := length_le_proofSize cs
    rw [violations, List.length_append, List.length_map]
    omega
  have size : (tseitin cs).size + 1 ≤ (violations cs).length * 9 := by
    rw [size_eq_sum_disjuncts, disjuncts_tseitin h]
    refine (List.sum_le_length_nsmul _ 9 (List.forall_mem_map.2 fun D hD => ?_)).trans (by simp)
    exact Nat.succ_le_succ (shortTerm_of_mem_violations hD).size_le
  omega

/-! ## Meaning -/

/-- If no term holds, then every variable has the value of its subformula, and so the constraints hold. -/
theorem tautology_tseitin (unsatisfiable : ∀ v, ∃ C ∈ cs, C.eval v = false) : (tseitin cs).Tautology := by
  intro x
  obtain ⟨value, has⟩ : ∃ value : Formula V → Bool, ∀ A a, (hasValue cs A a).eval x = true ↔ value A = a :=
    ⟨fun A => x ((cs.flatMap Formula.subformulas).idxOf A), fun A a => Formula.eval_literal x (_, a)⟩
  obtain ⟨C, hC, violated⟩ := unsatisfiable fun v => value (.var v)
  rw [Formula.eval_iff_disjuncts, disjuncts_tseitin (List.ne_nil_of_mem hC)]
  by_contra none
  have correct (A : Formula V) (h : ∀ B ∈ A.subformulas, ∀ D ∈ faults (hasValue cs) B, ¬D.eval x = true) :
      A.eval (fun v => value (.var v)) = value A := by
    clear none violated
    induction A with
    | var v => rfl
    | const c => simpa [Formula.subformulas, faults, Formula.eval, has, -Bool.not_eq_true, eq_comm (a := c)] using h
    | not A ih =>
      rw [Formula.subformulas, List.forall_mem_cons] at h
      have top := h.1
      rw [Formula.eval, ih h.2]
      cases hA : value A <;> simp [faults, Formula.eval, has, hA, -Bool.not_eq_true] at top <;> simp_all
    | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
      rw [Formula.subformulas, List.forall_mem_cons, List.forall_mem_append] at h
      have top := h.1 _ (List.mem_flatMap.2 ⟨value A, by simp, List.mem_map_of_mem (a := value B) (by simp)⟩)
      rw [Formula.eval, ihA h.2.1, ihB h.2.2]
      simp only [Formula.eval, Bool.and_eq_true, has, true_and] at top
      exact (Bool.not_eq_not.1 top).symm
  refine none ⟨_, mem_violations.2 ⟨C, hC, .inl rfl⟩, (has _ _).2 ?_⟩
  rw [← correct C fun B hB D hD holds => none ⟨D, mem_violations.2 ⟨C, hC, .inr ⟨B, hB, hD⟩⟩, holds⟩, violated]

/-- The subformula that the variable with number i stands for. -/
def namedBy (cs : List (Formula V)) (i : ℕ) : Formula V := (cs.flatMap Formula.subformulas)[i]?.getD (.const false)

theorem subst_hasValue (hC : C ∈ cs) (hA : A ∈ C.subformulas) (a : Bool) :
    (hasValue cs A a).subst (namedBy cs) = if a then A else ∼A := by
  have := List.getElem?_idxOf (List.mem_flatMap.2 ⟨C, hC, hA⟩)
  cases a <;> simp [hasValue, Formula.literal, Formula.subst, namedBy, this]

/-- When the variables are replaced by their subformulas, a fault of A becomes a contradiction in the variables of A. -/
theorem subst_faults (hC : C ∈ cs) (hA : A ∈ C.subformulas) :
    ∀ D ∈ (faults (hasValue cs) A).map (Formula.subst (namedBy cs)), D.vars ⊆ A.vars ∧ ∀ x, D.eval x = false := by
  have undo (B) (hB : B ∈ A.subformulas) := subst_hasValue hC (Formula.subformulas_subset hA hB)
  have self (B : Formula V) := B.mem_subformulas_self
  have whole := undo A (self A)
  cases A with
  | var v => simp [faults]
  | const c => cases c <;> simp [faults, whole, Formula.vars, Formula.eval]
  | not A => simp +contextual [faults, Formula.subst, whole, undo A (.tail _ (self A)), Formula.vars, Formula.eval]
  | and A B | or A B | imp A B =>
    have left := undo A (.tail _ (List.mem_append_left _ (self A)))
    have right := undo B (.tail _ (List.mem_append_right _ (self B)))
    simp +contextual [faults, Formula.subst, whole, left, right, Formula.vars, Formula.eval]

/-- Replacing each variable by its subformula undoes the encoding. -/
theorem denies_tseitin {r : ℕ} (h : cs ≠ []) (pos : 0 < r) (small : ∀ C ∈ cs, C.size ≤ r) : Denies (tseitin cs) cs r := by
  refine ⟨namedBy cs, fun i => ?_, fun D hD => ?_⟩
  · unfold namedBy
    cases e : (cs.flatMap Formula.subformulas)[i]? with
    | none => exact pos
    | some A =>
      obtain ⟨C, hC, hA⟩ := List.mem_flatMap.1 (List.mem_of_getElem? e)
      exact (size_le_of_mem_subformulas hA).trans (small C hC)
  rw [disjuncts_tseitin h] at hD
  refine ⟨(shortTerm_of_mem_violations hD).size_le, ?_⟩
  obtain ⟨C, hC, rfl | ⟨A, hA, fault⟩⟩ := mem_violations.1 hD
  · exact ⟨C, hC, by simp [subst_hasValue hC (Formula.mem_subformulas_self C), Formula.vars, Formula.eval]⟩
  · obtain ⟨vars, contradiction⟩ := subst_faults hC hA _ (List.mem_map_of_mem fault)
    exact ⟨C, hC, List.Subset.trans vars (vars_subset_of_mem_subformulas hA), fun x _ => contradiction x⟩

end Superquadratic
