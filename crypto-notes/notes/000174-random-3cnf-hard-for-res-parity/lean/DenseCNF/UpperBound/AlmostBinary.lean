import DenseCNF.UpperBound.Trees
/-!
# Refuting clauses that have two literals outside a small set of variables

Once the first `j` variables have values, such clauses form a 2-CNF. An unsatisfiable 2-CNF has a variable for both
values of which unit propagation ends in a conflict, and so it has a tree-like refutation of linear size.
-/
namespace DenseCNF.Easy
open ProofSystems

/-! ## 2-CNFs -/

section
variable {V : Type} {Φ : CNF V} {B : Set (Literal V)}

/-- When the literals of `B` are false, some clause of `Φ` shrinks to `l ∨ l'`, or to less. -/
def Shrinks (Φ : CNF V) (B : Set (Literal V)) (l l' : Literal V) : Prop := ∃ A ∈ Φ, ∀ k ∈ A, k ∈ B ∨ k = l ∨ k = l'

theorem Shrinks.symm {l l' : Literal V} (h : Shrinks Φ B l l') : Shrinks Φ B l' l := h.imp (by grind)

/-- The literals of `S` can all be made false, and this satisfies every clause of the 2-CNF that it touches. -/
structure Autarky (Φ : CNF V) (B S : Set (Literal V)) : Prop where
  consistent : ∀ v b, (v, b) ∈ S → (v, !b) ∉ S
  satisfies : ∀ l ∈ S, ∀ v b, Shrinks Φ B l (v, b) → (v, !b) ∈ S

/-- An autarky can be extended by the values of another. -/
theorem Autarky.extend {S S' : Set (Literal V)} (h : Autarky Φ B S) (h' : Autarky Φ B S') :
    Autarky Φ B (S ∪ {l ∈ S' | (l.1, !l.2) ∉ S}) where
  consistent v b := by have := h.consistent v b; have := h'.consistent v b; grind
  satisfies := by
    rintro l (hl | ⟨hl, free⟩) v b clause
    · exact .inl (h.satisfies l hl v b clause)
    · exact .inr ⟨h'.satisfies l hl v b clause, fun hv => free (h.satisfies (v, b) (by simpa using hv) _ _ clause.symm)⟩

variable [Fintype V]

/-- Unit propagation that cannot reach an autarky ends in a conflict, at two nodes for each literal. -/
theorem propagate (S : Set (Literal V)) (consistent : ∀ v b, (v, b) ∈ S → (v, !b) ∉ S)
    (doomed : ∀ S', S ⊆ S' → ¬Autarky Φ B S') : Refutes Φ (S ∪ B) (2 * Sᶜ.ncard + 1) := by
  induction S using WellFoundedGT.induction with | _ S ih =>
  obtain ⟨l, hl, v, b, ⟨A, hA, within⟩, new⟩ : ∃ l ∈ S, ∃ v b, Shrinks Φ B l (v, b) ∧ (v, !b) ∉ S := by
    by_contra! satisfies
    exact doomed S subset_rfl ⟨consistent, satisfies⟩
  have conflict : Refutes Φ (insert (v, b) (S ∪ B)) 1 := .leaf hA (by grind)
  by_cases known : (v, b) ∈ S
  · exact conflict.mono (Set.insert_subset (.inl known) subset_rfl) (by omega)
  have still_consistent (u c) : (u, c) ∈ insert (v, !b) S → (u, !c) ∉ insert (v, !b) S := by
    cases b <;> cases c <;> grind
  have more := Set.ssubset_insert new
  have rest := ih _ more still_consistent fun S' sub => doomed S' (more.le.trans sub)
  have fewer := Set.ncard_lt_ncard (compl_lt_compl_iff_lt.2 more)
  exact (conflict.ask v b (Set.insert_union ▸ rest)).mono subset_rfl (by omega)

/-- **An unsatisfiable 2-CNF is easy to refute.** We ask for a variable that the largest autarky leaves out. -/
theorem refutes_of_binary (unsatisfiable : ∀ x : V → Bool, ∃ u v, Shrinks Φ B (u, !x u) (v, !x v)) :
    Refutes Φ B (8 * Fintype.card V + 3) := by
  obtain ⟨S, autarky, largest⟩ := exists_maximal_of_wellFoundedGT (Autarky Φ B) ⟨∅, by simp, by simp⟩
  obtain ⟨v, free⟩ : ∃ v, ∀ b, (v, !b) ∉ S := by
    by_contra! total
    choose x hx using total
    obtain ⟨u, v, clause⟩ := unsatisfiable x
    exact autarky.consistent v _ (hx v) (autarky.satisfies _ (hx u) v _ clause)
  have fails (b : Bool) : Refutes Φ (insert (v, b) B) (4 * Fintype.card V + 1) := by
    have : ({(v, b)}ᶜ : Set _).ncard ≤ Fintype.card V * 2 := (Set.ncard_le_card _).trans (by simp)
    refine (propagate (B := B) {(v, b)} (by grind) fun S' sub other => free (!b) ?_).mono subset_rfl (by omega)
    rw [Bool.not_not]
    exact largest (autarky.extend other) Set.subset_union_left (.inr ⟨sub rfl, free b⟩)
  exact (Refutes.ask v true (fails _) (fails _)).mono subset_rfl (by omega)

end

/-! ## Almost binary clauses -/

variable {n j : ℕ} {Φ : CNF (Fin n)}

/-- All but at most two literals of `C` are on the first `j` variables. -/
def AlmostBinary (j : ℕ) (C : Clause (Fin n)) : Prop := ∃ l₁ l₂, ∀ l ∈ C, l.1 < j ∨ l = l₁ ∨ l = l₂

/-- The almost binary clauses of `Φ` are unsatisfiable on their own. -/
def AlmostBinaryContradiction (j : ℕ) (Φ : CNF (Fin n)) : Prop := ∀ x, ∃ C ∈ Φ, AlmostBinary j C ∧ ¬C.Holds x

/-- We try all values of the first `j` variables, and refute each of the 2-CNFs that remain. -/
theorem AlmostBinaryContradiction.refutes (contradiction : AlmostBinaryContradiction j Φ) (hn : 0 < n) :
    Refutes Φ ∅ (2 ^ (j + 4) * n) := by
  refine (Refutes.ask_all {v : Fin n | v < j} fun a => refutes_of_binary fun x => ?_).mono subset_rfl ?_
  · obtain ⟨C, hC, ⟨l₁, l₂, shape⟩, fails⟩ := contradiction fun v => if v < j then a v else x v
    refine ⟨l₁.1, l₂.1, C, hC, fun l hl => ?_⟩
    have wrong : (if l.1 < j then a l.1 else x l.1) ≠ l.2 := fun h => fails ⟨l, hl, h⟩
    split_ifs at wrong with early
    · exact .inl ⟨by simpa using early, wrong⟩
    · obtain rfl | rfl := (shape l hl).resolve_left early <;> simp [Bool.eq_not_of_ne wrong]
  · rw [Fin.card_filter_val_lt, Fintype.card_fin, pow_add, mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (min_le_right n j)) (by omega)

end DenseCNF.Easy
