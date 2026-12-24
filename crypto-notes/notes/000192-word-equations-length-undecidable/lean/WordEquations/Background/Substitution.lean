import WordEquations.Background.AffineForms

/-! # Renaming the variables of a word equation, and concatenating equations -/

namespace WordEquations

variable {α : Type} {σ τ : ℕ → List α} {ρ : ℕ → ℕ} {E F : Pattern α}

/-! ## Strings of letters and variables -/

@[simp] theorem substitute_nil : substitute σ [] = [] := rfl
@[simp] theorem substitute_letter (a : α) : substitute σ (letter a :: E) = a :: substitute σ E := rfl
@[simp] theorem substitute_var (n : ℕ) : substitute σ (var n :: E) = σ n ++ substitute σ E := rfl
@[simp] theorem substitute_append : substitute σ (E ++ F) = substitute σ E ++ substitute σ F := List.flatMap_append

@[simp] theorem occurrences_nil : occurrences ([] : Pattern α) = [] := rfl
@[simp] theorem occurrences_letter (a : α) : occurrences (letter a :: E) = occurrences E := rfl
@[simp] theorem occurrences_var (n : ℕ) : occurrences (var n :: E) = n :: occurrences E := rfl
@[simp] theorem occurrences_append : occurrences (E ++ F) = occurrences E ++ occurrences F := List.filterMap_append

@[simp] theorem occurrences_map_var (l : List ℕ) : occurrences (l.map (var (α := α))) = l := by
  induction l <;> simp [*]

/-- Only the variables that occur matter. -/
theorem substitute_congr (h : ∀ n ∈ occurrences E, σ n = τ n) : substitute σ E = substitute τ E := by
  induction E with
  | nil => rfl
  | cons s E ih => cases s <;> simp_all

/-- Puts the variable `ρ n` in place of the variable `n`. -/
def renameVars (ρ : ℕ → ℕ) (E : Pattern α) : Pattern α :=
  E.map fun
    | letter a => letter a
    | var n => var (ρ n)

@[simp] theorem substitute_renameVars : substitute σ (renameVars ρ E) = substitute (fun n => σ (ρ n)) E := by
  induction E with
  | nil => rfl
  | cons s E ih => cases s <;> simp_all [renameVars]

@[simp] theorem occurrences_renameVars : occurrences (renameVars ρ E) = (occurrences E).map ρ := by
  induction E with
  | nil => rfl
  | cons s E ih => cases s <;> simp_all [renameVars]

/-- The length of a string, as an affine form in the lengths of the variables. -/
def lengthForm (E : Pattern α) : AffineForm ℕ :=
  ⟨(occurrences E).map fun n => (1, n), E.length - (occurrences E).length⟩

@[simp] theorem eval_lengthForm : (lengthForm E).eval (fun n => (σ n).length) = (substitute σ E).length := by
  induction E with
  | nil => rfl
  | cons s E ih => cases s <;> simp [lengthForm, AffineForm.eval] at ih ⊢ <;> omega

/-! ## Equations -/

namespace WordEquation

/-- Renames the variables on both sides. -/
def rename (ρ : ℕ → ℕ) (E : WordEquation α) : WordEquation α := ⟨renameVars ρ E.left, renameVars ρ E.right⟩

/-- The system E₁ = F₁, …, Eᵣ = Fᵣ gives the equation E₁⋯Eᵣ = F₁⋯Fᵣ. A system is called regular if this equation is. -/
def concat (system : List (WordEquation α)) : WordEquation α :=
  ⟨system.flatMap fun E => E.left, system.flatMap fun E => E.right⟩

variable {E : WordEquation α} {system system' : List (WordEquation α)}

@[simp] theorem isSolution_rename : (E.rename ρ).IsSolution σ ↔ E.IsSolution fun n => σ (ρ n) := by
  simp [IsSolution, rename]

@[simp] theorem variables_rename : (E.rename ρ).variables = E.variables.map ρ := by
  simp [WordEquation.variables, rename]

theorem IsStrictlyRegular.isRegular (h : E.IsStrictlyRegular) : E.IsRegular := ⟨h.1, h.2.nodup_iff.1 h.1⟩

theorem IsStrictlyRegular.rename (h : E.IsStrictlyRegular) (inj : ρ.Injective) : (E.rename ρ).IsStrictlyRegular := by
  simpa only [IsStrictlyRegular, WordEquation.rename, occurrences_renameVars] using ⟨h.1.map inj, h.2.map ρ⟩

theorem concat_map_rename : concat (system.map (rename ρ)) = (concat system).rename ρ := by
  simp [concat, rename, renameVars, List.flatMap_map, List.map_flatMap]

/-- Two strictly regular systems with no variable in common form a strictly regular system. -/
theorem IsStrictlyRegular.append (h : (concat system).IsStrictlyRegular) (h' : (concat system').IsStrictlyRegular)
    (disjoint : ∀ m ∈ (concat system).variables, ∀ n ∈ (concat system').variables, m ≠ n) :
    (concat (system ++ system')).IsStrictlyRegular := by
  simp only [IsStrictlyRegular, concat, List.flatMap_append, occurrences_append, List.nodup_append]
  exact ⟨⟨h.1, h'.1, fun m hm n hn => disjoint m (List.mem_append_left _ hm) n (List.mem_append_left _ hn)⟩,
    h.2.append h'.2⟩

/-- A system is equivalent to its concatenation together with the constraints |Eᵢ| = |Fᵢ|. -/
theorem isSolution_concat_iff :
    ((concat system).IsSolution σ ∧ ∀ E ∈ system, (substitute σ E.left).length = (substitute σ E.right).length) ↔
      ∀ E ∈ system, E.IsSolution σ := by
  induction system with
  | nil => simp [concat, IsSolution]
  | cons E system ih =>
    simp only [List.forall_mem_cons, ← ih]
    simp only [concat, IsSolution, List.flatMap_cons, substitute_append]
    exact ⟨fun ⟨h, first, rest⟩ => ⟨(List.append_inj h first).1, (List.append_inj h first).2, rest⟩,
      fun ⟨first, h, rest⟩ => ⟨by rw [first, h], by rw [first], rest⟩⟩

end WordEquation

/-! ## Variables that only the constraints mention -/

namespace ConstrainedEquation

variable {I : ConstrainedEquation α}

/-- Puts each variable that occurs only in the constraints in front of both sides. -/
def pad (I : ConstrainedEquation α) : ConstrainedEquation α :=
  let mentioned := I.constraints.flatMap fun f => f.terms.map fun t => t.2
  let new := (List.range (mentioned.sum + 1)).filter fun n => decide (n ∈ mentioned ∧ n ∉ I.equation.variables)
  ⟨⟨new.map var ++ I.equation.left, new.map var ++ I.equation.right⟩, I.constraints⟩

theorem isSolution_pad : I.pad.IsSolution σ ↔ I.IsSolution σ := by
  simp [pad, IsSolution, WordEquation.IsSolution]

theorem variables_subset_pad : I.equation.variables ⊆ I.pad.equation.variables := by
  intro n
  simp only [pad, WordEquation.variables, occurrences_append, List.mem_append]
  tauto

theorem isStrictlyRegular_pad (h : I.equation.IsStrictlyRegular) : I.pad.IsStrictlyRegular := by
  refine ⟨⟨?_, ?_⟩, fun f hf t ht => ?_⟩
  · simp only [pad, occurrences_append, occurrences_map_var, List.nodup_append]
    refine ⟨List.nodup_range.filter _, h.1, fun m hm n hn same => ?_⟩
    exact (of_decide_eq_true (List.mem_filter.1 hm).2).2 (List.mem_append_left _ (same ▸ hn))
  · simpa only [pad, occurrences_append] using h.2.append_left _
  · by_cases old : t.2 ∈ I.equation.variables
    · exact variables_subset_pad old
    · have mentioned : t.2 ∈ I.constraints.flatMap fun f => f.terms.map fun t => t.2 :=
        List.mem_flatMap.2 ⟨f, hf, List.mem_map_of_mem ht⟩
      refine List.mem_append_left _ ?_
      simp only [pad, occurrences_append, occurrences_map_var]
      exact List.mem_append_left _ (List.mem_filter.2 ⟨List.mem_range.2
        (Nat.lt_succ_of_le (List.single_le_sum (by simp) _ mentioned)), decide_eq_true ⟨mentioned, old⟩⟩)

end ConstrainedEquation

end WordEquations
