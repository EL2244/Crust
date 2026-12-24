import TriangleKeys.Appendix.Winograd

/-!
# The square of the Coppersmith–Winograd tensor

The square is graded of degree 4. Twelve of its fifteen components have a level 0, and these are matrix products. Each of
the other three is graded again, by the levels of the first factor, into four parts that are matrix products. To treat all
components alike, we give each of the twelve a single part.
-/

noncomputable section
namespace TriangleKeys.Appendix
open Finset Real Var

variable {q : ℕ} {e f : Levels}

/-- The level of a variable of the square. -/
def squareLevel (v : Fin 2 → Var q) : ℕ := (v 0).level + (v 1).level

/-- The components that need not be split. -/
abbrev HasZero (e : Levels) : Prop := ∃ j, e j = 0

/-- The second grading of the component `e`. -/
def sublevel (e : Levels) (v : Fin 2 → Var q) : ℕ := if HasZero e then 0 else (v 0).level

/-- The parts of the component `e`. -/
def parts (e : Levels) : Finset Levels := if HasZero e then {0} else {f ∈ simplex 2 | ∀ j, f j ≤ e j}

/-- The number of monomials of the component with the levels `0`, `u` and `4 - u`. -/
def Λ (q u : ℕ) : ℕ := if u = 2 then q ^ 2 + 2 else if u = 1 ∨ u = 3 then 2 * q else 1

/-- The logarithms of the sides of the part `f` of the component `e`. -/
def partSides (q : ℕ) (e f : Levels) (j : Fin 3) : ℝ :=
  if HasZero e then if e j = 0 then logb 2 (Λ q (e (j + 1))) else 0 else componentSides q f j + componentSides q (e - f) j

/-! ## The list of parts -/

theorem parts_nonempty (e : Levels) : (parts e).Nonempty := by
  rw [parts]
  split_ifs with zero
  · exact singleton_nonempty _
  have pos (j : Fin 3) : 1 ≤ e j := Nat.pos_of_ne_zero (not_exists.1 zero j)
  exact ⟨![1, 1, 0], mem_filter.2 ⟨mem_simplex.2 rfl, (forall_directions 0).2 ⟨pos _, pos _, Nat.zero_le _⟩⟩⟩

theorem not_hasZero (j : Fin 3) : ¬HasZero (cyclic j 2 1 1) := by simp [HasZero, exists_directions j]

theorem sum_parts (j : Fin 3) (F : Levels → ℝ) : ∑ f ∈ parts (cyclic j 2 1 1), F f =
    F (cyclic j 0 1 1) + (F (cyclic j 1 0 1) + F (cyclic j 1 1 0)) + F (cyclic j 2 0 0) := by
  rw [parts, ite_eq_right (not_hasZero j), sum_filter, sum_simplex j]
  simp [sum_range_succ, forall_directions j]

/-- Every monomial of the square lies in a part of a component. -/
theorem mem_parts {v : Fin 3 → Fin 2 → Var q} (monomial : (W q).pow 2 v) :
    let e j := squareLevel (v j)
    e ∈ simplex 4 ∧ (fun j => sublevel e (v j)) ∈ parts e := by
  have left := W.sum_level (monomial 0)
  have right := W.sum_level (monomial 1)
  refine ⟨mem_simplex.2 (by simp only [squareLevel, sum_add_distrib, left, right]), ?_⟩
  simp only [sublevel, parts]
  split_ifs
  · exact mem_singleton_self _
  · exact mem_filter.2 ⟨mem_simplex.2 left, fun _ => Nat.le_add_right ..⟩

/-! ## The parts are matrix products -/

theorem card_squareLevel {u : ℕ} (le : u ≤ 4) : #{v : Fin 2 → Var q | squareLevel v = u} = Λ q u := by
  rw [card_filter, ← (finTwoArrowEquiv (Var q)).symm.sum_comp]
  change (∑ v : Var q × Var q, if v.1.level + v.2.level = u then 1 else 0) = _
  simp only [Fintype.sum_prod_type, Var.sum_univ, level]
  interval_cases u <;> simp [Λ] <;> ring

/-- A component with the level 0 in some direction has only one variable there. -/
theorem hasProduct_of_hasZero (pos : 0 < q) (total : ∑ j, e j = 4) (zero : HasZero e) :
    ((W q).pow 2).HasProduct (fun j v => squareLevel v = e j) fun j => if e j = 0 then logb 2 (Λ q (e (j + 1))) else 0 := by
  obtain ⟨j, zero⟩ := zero
  rw [sum_directions j] at total
  have count := card_squareLevel (q := q) (u := e (j + 1)) (by omega)
  have monomials (v : Fin 3 → Fin 2 → Var q) (corner : v j = fun _ => first) :
      (W q).pow 2 v ↔ v (j + 2) = partner ∘ v (j + 1) :=
    (forall_congr' fun t => W_iff (v := (v · t)) (congrFun corner t)).trans funext_iff.symm
  refine (Tensor.hasProduct_of_matching (B := fun j v => squareLevel v = e j) j _ partner_injective.comp_left monomials
    (s := {v | squareLevel v = e (j + 1)}) (by rw [count, Λ]; split_ifs <;> omega) fun v mem => ?_).mono (fun _ _ => id) ?_
  · have here := (mem_filter.1 mem).2
    have opposite : squareLevel v + squareLevel (partner ∘ v) = 4 :=
      (add_add_add_comm ..).trans (congrArg₂ (· + ·) (level_add_level_partner _) (level_add_level_partner _))
    exact ⟨zero.symm, here, by omega⟩
  · have single (k : Fin 3) (corner : e k = 0 → e (k + 1) = 0 ∨ e (k + 1) = 4) :
        (if e k = 0 then logb 2 (Λ q (e (k + 1))) else 0) ≤ 0 := by
      split_ifs with vanishes
      · rcases corner vanishes with eq | eq <;> simp [eq, Λ]
      · rfl
    rw [forall_directions j, cyclic_first, cyclic_second, cyclic_third, count]
    exact ⟨(ite_eq_left zero).le, single _ (by simp only [next_next]; omega), single _ (by simp [zero])⟩

theorem hasProduct_part (pos : 0 < q) (component : e ∈ simplex 4) (part : f ∈ parts e) :
    ((W q).pow 2).HasProduct (fun j v => squareLevel v = e j ∧ sublevel e v = f j) (partSides q e f) := by
  rw [mem_simplex] at component
  by_cases zero : HasZero e
  · rw [parts, ite_eq_left zero, mem_singleton] at part
    exact (hasProduct_of_hasZero pos component zero).mono (fun j v eq => ⟨eq, part ▸ ite_eq_left zero⟩) fun j => (ite_eq_left zero).le
  rw [parts, ite_eq_right zero, mem_filter, mem_simplex] at part
  have rest (j : Fin 3) : f j + (e - f) j = e j := Nat.add_sub_cancel' (part.2 j)
  have total : ∑ j, (e - f) j = 2 := by
    rw [← sum_congr rfl fun j _ => rest j, sum_add_distrib, part.1] at component
    omega
  refine (Tensor.HasProduct.pi fun t => hasProduct_component pos (e := ![f, e - f] t) ?_).mono
    (fun j v kept => ?_) fun j => ?_
  · fin_cases t
    exacts [part.1, total]
  · exact ⟨(congrArg₂ (· + ·) (kept 0) (kept 1)).trans (rest j), (ite_eq_right zero).trans (kept 0)⟩
  · rw [partSides, ite_eq_right zero, Fin.sum_univ_two]
    rfl

end TriangleKeys.Appendix
