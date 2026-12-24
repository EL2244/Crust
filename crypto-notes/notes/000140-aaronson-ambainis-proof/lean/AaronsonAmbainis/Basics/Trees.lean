import AaronsonAmbainis.Definitions.ProductSpaces

/-! # Operations on decision trees -/

noncomputable section
namespace AaronsonAmbainis.QueryTree

variable {Ω : ProductSpace} {β γ : Type}

attribute [simp] eval queries rounds queried

theorem card_queried_le (t : QueryTree Ω β) (x : Ω) : (t.queried x).card ≤ t.queries x := by
  induction t with
  | output b => simp
  | read S next ih => exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left (ih _) _)

/-! ## Leaves -/

theorem mem_leaf_self (t : QueryTree Ω β) (x : Ω) : x ∈ t.leaf x := fun _ _ => rfl

theorem mem_leaf_read {S : Finset Ω.Coord} {next : (∀ i : S, Ω.Value i) → QueryTree Ω β} {x z : Ω} :
    z ∈ (read S next).leaf x ↔ S.restrict z = S.restrict x ∧ z ∈ (next (S.restrict x)).leaf x := by
  simp [leaf, or_imp, forall_and, funext_iff]

/-- All the inputs of a leaf lead to the same queries. -/
theorem queried_eq_of_mem_leaf {t : QueryTree Ω β} {x z : Ω} (h : z ∈ t.leaf x) : t.queried z = t.queried x := by
  induction t with
  | output b => rfl
  | read S next ih => rw [queried, queried, (mem_leaf_read.1 h).1, ih _ (mem_leaf_read.1 h).2]

/-- All the inputs of a leaf lead to the same output. -/
theorem eval_eq_of_mem_leaf {t : QueryTree Ω β} {x z : Ω} (h : z ∈ t.leaf x) : t.eval z = t.eval x := by
  induction t with
  | output b => rfl
  | read S next ih => rw [eval, eval, (mem_leaf_read.1 h).1, ih _ (mem_leaf_read.1 h).2]

/-! ## Reading one coordinate -/

/-- Read coordinate `i`, and go on according to its value. -/
def readOne (i : Ω.Coord) (next : Ω.Value i → QueryTree Ω β) : QueryTree Ω β :=
  read {i} fun answers => next (answers ⟨i, Finset.mem_singleton_self i⟩)

@[simp] theorem eval_readOne (i : Ω.Coord) (next : Ω.Value i → QueryTree Ω β) (x : Ω) :
    (readOne i next).eval x = (next (x i)).eval x := rfl

@[simp] theorem queries_readOne (i : Ω.Coord) (next : Ω.Value i → QueryTree Ω β) (x : Ω) :
    (readOne i next).queries x = 1 + (next (x i)).queries x := by simp [readOne]

/-! ## Changing the output -/

/-- Apply `φ` to the output. -/
def map (φ : β → γ) : QueryTree Ω β → QueryTree Ω γ
  | output b => output (φ b)
  | read S next => read S fun answers => (next answers).map φ

@[simp] theorem eval_map (φ : β → γ) (t : QueryTree Ω β) (x : Ω) : (t.map φ).eval x = φ (t.eval x) := by
  induction t <;> simp [map, *]

@[simp] theorem queries_map (φ : β → γ) (t : QueryTree Ω β) (x : Ω) : (t.map φ).queries x = t.queries x := by
  induction t <;> simp [map, *]

@[simp] theorem rounds_map (φ : β → γ) (t : QueryTree Ω β) (x : Ω) : (t.map φ).rounds x = t.rounds x := by
  induction t <;> simp [map, *]

@[simp] theorem queried_map (φ : β → γ) (t : QueryTree Ω β) (x : Ω) : (t.map φ).queried x = t.queried x := by
  induction t <;> simp [map, *]

@[simp] theorem leaf_map (φ : β → γ) (t : QueryTree Ω β) (x : Ω) : (t.map φ).leaf x = t.leaf x := by simp [leaf]

/-! ## Stopping early -/

/-- A tree can be made to give up, with the output `b`, rather than exceed `D` queries. -/
theorem exists_truncation (t : QueryTree Ω β) (b : β) (D : ℕ) :
    ∃ t' : QueryTree Ω β, ∀ x, t'.queries x ≤ D ∧ t'.eval x = if t.queries x ≤ D then t.eval x else b := by
  induction t generalizing D with
  | output b' => exact ⟨output b', by simp⟩
  | read S next ih =>
    by_cases hS : S.card ≤ D
    · choose t' ht' using fun answers => ih answers (D - S.card)
      simp only [Nat.le_sub_iff_add_le' hS] at ht'
      exact ⟨read S t', fun x => ht' _ x⟩
    · exact ⟨output b, fun x => ⟨by simp, (ite_eq_right (by simp only [queries]; omega)).symm⟩⟩

end AaronsonAmbainis.QueryTree
