import LovaszSchrijver.Nodes
import Shared.ProofSystems.Tseitin.Basic

/-!
# What the lifted formula says, and how large it is

An assignment is a row of pointers together with a column of tables. It falsifies one clause for each vertex that its
hidden bits violate, so the lifted formula holds exactly when the hidden bits satisfy the Tseitin formula.
-/

noncomputable section

namespace LSLowerBound
open ProofSystems Finset
variable {V E : Type} {t d : ℕ} {x : Row E t} {y : Column E t}

/-- The values that a row and a column give to the variables. -/
def assignment (x : Row E t) (y : Column E t) : Var E t → Bool
  | .address e i => (x e).1 i
  | .bit e => (x e).2
  | .entry e a => y e a

theorem exists_assignment (w : Var E t → Bool) : ∃ x y, assignment x y = w :=
  ⟨fun e => (fun i => w (.address e i), w (.bit e)), fun e a => w (.entry e a), funext fun v => by cases v <;> rfl⟩

/-- The pointer of an edge, and the entry that it addresses. -/
def view (x : Row E t) (y : Column E t) (e : E) : Address t × Bool × Bool := ((x e).1, (x e).2, y e (x e).1)

theorem holds_differsFrom {e : E} {p : Address t × Bool × Bool} :
    (differsFrom e p).Holds (assignment x y) ↔ view x y e ≠ p := by
  obtain ⟨a, r, b⟩ := p
  have literals : (differsFrom e (a, r, b)).Holds (assignment x y) ↔ (x e).2 ≠ r ∨ y e a ≠ b ∨ (x e).1 ≠ a := by
    simp only [Clause.Holds, differsFrom, List.mem_cons, List.mem_ofFn, exists_eq_or_imp, exists_exists_eq_and,
      assignment, Bool.eq_not, Function.ne_iff]
  rw [literals, view]
  grind

theorem length_differsFrom (e : E) (p : Address t × Bool × Bool) : (differsFrom e p).length = t + 2 := by
  simp [differsFrom]

variable [Fintype E] {G : Multigraph V E} {charge : V → ZMod 2} {u : V}

/-- The clause that excludes the pointers and entries `p` on the edges at a vertex. -/
def excluding (p : G.cut {u} → Address t × Bool × Bool) : Clause (Var E t) :=
  univ.toList.flatMap fun e : G.cut {u} => differsFrom e.1 (p e)

theorem holds_excluding {p : G.cut {u} → Address t × Bool × Bool} :
    (excluding p).Holds (assignment x y) ↔ (fun e : G.cut {u} => view x y e) ≠ p := by
  simp only [Function.ne_iff, ← holds_differsFrom, Clause.Holds, excluding, List.mem_flatMap, mem_toList, mem_univ,
    true_and]
  exact ⟨fun ⟨w, ⟨e, he⟩, hw⟩ => ⟨e, w, he, hw⟩, fun ⟨e, w, he, hw⟩ => ⟨w, ⟨e, he⟩, hw⟩⟩

theorem length_excluding (p : G.cut {u} → Address t × Bool × Bool) : (excluding p).length = #(G.cut {u}) * (t + 2) := by
  simp [excluding, length_differsFrom]

/-- A vertex is violated if the hidden bits on its edges have the wrong sum. -/
theorem violates_iff : Violates G charge u x y ↔ ∑ e ∈ G.cut {u}, ((hidden x y e).toNat : ZMod 2) ≠ charge u := by
  have count (b : Bool) : (if b = true then 1 else 0) = b.toNat := by cases b <;> rfl
  simp only [Violates, Tseitin.HoldsAt, card_filter, count, Nat.cast_sum]

variable [DecidableEq E]

theorem view_mem_violations : (fun e : G.cut {u} => view x y e) ∈ violations G charge t u ↔ Violates G charge u x y := by
  rw [violates_iff, ← sum_coe_sort]
  exact mem_filter.trans (and_iff_right (mem_univ _))

variable [Fintype V]

theorem mem_liftedTseitin {C : Clause (Var E t)} :
    C ∈ liftedTseitin G charge t ↔ ∃ u, ∃ p ∈ violations G charge t u, excluding p = C := by
  simp [liftedTseitin, excluding]

/-- Each clause belongs to a vertex, and is false only where that vertex is violated. -/
theorem exists_vertex_of_mem_liftedTseitin {C : Clause (Var E t)} (hC : C ∈ liftedTseitin G charge t) :
    ∃ u, ∀ x y, ¬C.Holds (assignment x y) → Violates G charge u x y := by
  obtain ⟨u, p, hp, rfl⟩ := mem_liftedTseitin.1 hC
  refine ⟨u, fun x y fails => view_mem_violations.1 ?_⟩
  rwa [not_not.1 (holds_excluding.not.1 fails)]

/-- The lifted formula is the Tseitin formula of the hidden bits. -/
theorem holds_liftedTseitin :
    (liftedTseitin G charge t).Holds (assignment x y) ↔ (Tseitin.formula G charge).Holds (hidden x y) := by
  rw [Tseitin.holds_formula]
  refine ⟨fun holds u => ?_, fun holds C hC => ?_⟩ <;> by_contra fails
  · exact holds_excluding.1 (holds _ (mem_liftedTseitin.2 ⟨u, _, view_mem_violations.2 fails, rfl⟩)) rfl
  · obtain ⟨u, hu⟩ := exists_vertex_of_mem_liftedTseitin hC
    exact hu x y fails (holds u)

theorem not_satisfiable_liftedTseitin (odd : ∑ u, charge u = 1) : ¬(liftedTseitin G charge t).Satisfiable := by
  rintro ⟨w, holds⟩
  obtain ⟨x, y, rfl⟩ := exists_assignment w
  exact Tseitin.not_satisfiable odd ⟨_, holds_liftedTseitin.1 holds⟩

theorem widthAtMost_liftedTseitin (degree : ∀ u, G.degree u ≤ d) :
    (liftedTseitin G charge t).WidthAtMost (d * (t + 2)) := by
  intro C hC
  obtain ⟨u, p, -, rfl⟩ := mem_liftedTseitin.1 hC
  rw [length_excluding]
  exact Nat.mul_le_mul_right _ ((Tseitin.card_cut_singleton_le u).trans (degree u))

theorem length_liftedTseitin_le (degree : ∀ u, G.degree u ≤ d) :
    (liftedTseitin G charge t).length ≤ Fintype.card V * (2 ^ (t + 2)) ^ d := by
  have atVertex (u : V) : #(violations G charge t u) ≤ (2 ^ (t + 2)) ^ d :=
    calc #(violations G charge t u) ≤ Fintype.card (G.cut {u} → Address t × Bool × Bool) := card_le_univ _
      _ = (2 ^ (t + 2)) ^ #(G.cut {u}) := by simp [pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) ((Tseitin.card_cut_singleton_le u).trans (degree u))
  simpa [liftedTseitin] using sum_le_sum fun u (_ : u ∈ univ) => atVertex u

end LSLowerBound
