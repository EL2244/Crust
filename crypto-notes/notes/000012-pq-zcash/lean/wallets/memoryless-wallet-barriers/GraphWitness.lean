import OneBadEdge
import StarStep
/-! Instances of one_bad and star, and counterexamples when a hypothesis is weakened. -/
def tri (x y : Fin 3) : Prop := x ≠ y
instance (x y : Fin 3) : Decidable (tri x y) := inferInstanceAs (Decidable (x ≠ y))
/-- A star with centre 0 and three leaves meets the hypotheses of star. -/
def k13 (x y : Fin 4) : Prop := x ≠ y ∧ (x = 0 ∨ y = 0)
instance (x y : Fin 4) : Decidable (k13 x y) := inferInstanceAs (Decidable (_ ∧ _))
theorem star_member : (∀ x y, k13 x y → k13 y x) ∧ (∀ x, ¬ k13 x x) ∧ k13 0 1 ∧
    ∀ b, k13 0 b → ∀ c, c ≠ 0 → c ≠ b → (∃ x, k13 c x) → (∀ x, k13 c x → x = 0) ∨ (∀ x, k13 c x → x = b) := by decide
/-- If the other vertices may be joined to both a and b, the triangle has no common vertex. -/
theorem star_needs_one_neighbor : (∀ x y, tri x y → tri y x) ∧ (∀ x, ¬ tri x x) ∧ tri 0 1 ∧ (∀ b, tri 0 b → ∀ c, c ≠ 0 → c ≠ b → ∀ x, tri c x → x = 0 ∨ x = b) ∧
    ¬ ∃ z, ∀ x y, tri x y → x = z ∨ y = z := by decide
/-- If a has no neighbor, nothing is asked of the graph: two disjoint edges 12 and 34. -/
def two (x y : Fin 5) : Prop := (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨ (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3)
instance (x y : Fin 5) : Decidable (two x y) := inferInstanceAs (Decidable (_ ∨ _))
theorem star_needs_neighbor : (∀ x y, two x y → two y x) ∧ (∀ x, ¬ two x x) ∧ (∀ b, ¬ two 0 b) ∧ ¬ ∃ z, ∀ x y, two x y → x = z ∨ y = z := by decide
/-- The rule for one neighbor of a is not enough: the path 2 - 0 - 1 - 3 meets it for b = 1. -/
def path (x y : Fin 4) : Prop := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨ (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1)
instance (x y : Fin 4) : Decidable (path x y) := inferInstanceAs (Decidable (_ ∨ _))
theorem star_needs_every_neighbor : (∀ x y, path x y → path y x) ∧ (∀ x, ¬ path x x) ∧ path 0 1 ∧
    (∀ c, c ≠ 0 → c ≠ 1 → (∀ x, path c x → x = 0) ∨ (∀ x, path c x → x = 1)) ∧ ¬ ∃ z, ∀ x y, path x y → x = z ∨ y = z := by decide
/-- In the triangle with single commitments at vertex 2 only, one_bad applies and the edge 01 is bad: the exception is needed. -/
theorem one_bad_member : let single : Fin 3 → Fin 3 → Prop := fun c _ => c = 2
    (∀ x y, tri x y → tri y x) ∧ (∀ x, ¬ tri x x) ∧ (∀ c d, c ≠ 0 → c ≠ 1 → tri c d → single c d) ∧
      tri 0 1 ∧ ¬ single 0 1 ∧ ¬ single 1 0 := by intro single; simp only [single]; decide
#print axioms star_member
#print axioms star_needs_one_neighbor
#print axioms star_needs_neighbor
#print axioms star_needs_every_neighbor
#print axioms one_bad_member
