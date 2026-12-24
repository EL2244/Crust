import RandomFrege.Stacks.Moves
/-!
# Predictors and selectors

A predictor draws up a list of clauses from a point. It predicts a violated clause if the clause is on the list drawn up
*after* it has been resampled, which can only be a lucky guess.
-/
noncomputable section
namespace RandomFrege
open Finset
variable {κ : Constants} {Φ : SparseCNF κ} {α : Type}

abbrev Predictor (Φ : SparseCNF κ) := Point Φ.Var → Finset Φ.Clause

def Predicts (W : Predictor Φ) (x : Point Φ.Var) (C : Φ.Clause) : Prop := Violated x C ∧ C ∈ W x⟪C⟫

def Evades (x : Point Φ.Var) (W : Predictor Φ) : Prop := ∀ C, Violated x C → C ∉ W x⟪C⟫

variable {x : Point Φ.Var} {W W' : Predictor Φ}

theorem Evades.subset (h : Evades x W) (sub : ∀ y, W' y ⊆ W y) : Evades x W' := fun C hC mem => h C hC (sub _ mem)

theorem Evades.left (h : Evades x fun y => W y ∪ W' y) : Evades x W := h.subset fun _ => subset_union_left

theorem Evades.right (h : Evades x fun y => W y ∪ W' y) : Evades x W' := h.subset fun _ => subset_union_right

/-- The variables `I_F` whose popping changes `F`. (The paper also counts pushes, which are not needed.) -/
def sensitiveVars (F : Point Φ.Var → α) (x : Point Φ.Var) : Finset Φ.Var :=
  open Classical in {v | F (pop {v} x) ≠ F x}

/-- The predictor `N_F`: the clauses with more than `q` variables that are sensitive somewhere nearby. -/
def sensitiveClauses (F : Point Φ.Var → α) : Predictor Φ := fun x => heavyClauses (nearby κ.ρ (sensitiveVars F) x)

/-- A selector points to violated clauses. -/
def IsSelector (π : Point Φ.Var → Finset Φ.Clause) : Prop := ∀ x, AllViolated x (π x)

/-- The predictor `N*_π` of a selector. -/
def selectorList (π : Point Φ.Var → Finset Φ.Clause) : Predictor Φ := fun x => sensitiveClauses π x ∪ nearby κ.ρ π x

/-- The first set of at most `r` clauses with the property `P`, in a fixed order, or `∅` if there is none. -/
def firstSet (P : Finset Φ.Clause → Prop) : Finset Φ.Clause :=
  open Classical in ((subsetsUpTo κ.r univ).toList.find? fun J => decide (P J)).getD ∅

theorem firstSet_spec (P : Finset Φ.Clause → Prop) :
    #(firstSet P) ≤ κ.r ∧ (P (firstSet P) ∨ firstSet P = ∅ ∧ ∀ J, #J ≤ κ.r → ¬ P J) := by
  unfold firstSet
  generalize found : List.find? _ _ = o
  cases o with
  | none => exact ⟨by simp, .inr ⟨rfl, by simpa using found⟩⟩
  | some J => exact ⟨by simpa using List.mem_of_find?_eq_some found, .inl (by simpa using List.find?_some found)⟩

theorem isSelector_firstSet {P : Point Φ.Var → Finset Φ.Clause → Prop} (h : ∀ x J, P x J → AllViolated x J) :
    IsSelector fun x => firstSet (P x) :=
  fun x => (firstSet_spec (P x)).2.elim (h x _) fun none => by simp [none.1]

/-- The selector `π_W` of the first clause that `W` predicts. -/
def firstPredicted (W : Predictor Φ) (x : Point Φ.Var) : Finset Φ.Clause := firstSet fun J => ∃ C, J = {C} ∧ Predicts W x C

theorem isSelector_firstPredicted (W : Predictor Φ) : IsSelector (firstPredicted W) :=
  isSelector_firstSet fun _ _ ⟨_, eq, predicts⟩ => eq ▸ allViolated_singleton.2 predicts.1

theorem firstPredicted_spec (W : Predictor Φ) (x : Point Φ.Var) :
    (∃ C, firstPredicted W x = {C} ∧ Predicts W x C) ∨ firstPredicted W x = ∅ ∧ Evades x W :=
  (firstSet_spec fun J => ∃ C, J = {C} ∧ Predicts W x C).2.imp_right fun none =>
    ⟨none.1, fun C violated mem => none.2 {C} ((card_singleton C).trans_le κ.r_pos) ⟨C, rfl, violated, mem⟩⟩

theorem evades_of_firstPredicted (h : firstPredicted W x = ∅) : Evades x W := by
  obtain ⟨C, eq, -⟩ | none := firstPredicted_spec W x
  exacts [absurd (eq.symm.trans h) (singleton_ne_empty C), none.2]

theorem predicts_of_mem_firstPredicted {C : Φ.Clause} (h : C ∈ firstPredicted W x) : Predicts W x C := by
  obtain ⟨D, eq, predicts⟩ | none := firstPredicted_spec W x <;> simp_all

end RandomFrege
