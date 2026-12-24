import RandomFrege.Reduction.Disjuncts
/-!
# The depth in the statements is the depth in the paper

Section 8.1 defines the depth of a formula by rewriting it with ¬ and ∨ alone. We copy that definition, and show that it
gives the same number as `Formula.alternations`.
-/
namespace RandomFrege.Printed
open ProofSystems.Frege ProofSystems.Frege.Formula
variable {V : Type}

/-- Rewrite `A ∧ B` as `¬(¬A ∨ ¬B)`, and `A → B` as `¬A ∨ B`. -/
def translate : Formula V → Formula V
  | .not A => .not (translate A)
  | .or A B => .or (translate A) (translate B)
  | .and A B => .not (.or (.not (translate A)) (.not (translate B)))
  | .imp A B => .or (.not (translate A)) (translate B)
  | A => A

def disj : Formula V → List (Formula V)
  | .or A B => disj A ++ disj B
  | .not (.not A) => disj A
  | A => [A]

theorem size_disj_le {A B : Formula V} (h : B ∈ disj A) : B.size ≤ A.size := by
  fun_induction disj A <;> grind [size]

/-- Variables and constants have depth 0, negation does not change the depth, and the depth of a disjunction is one more
than the largest depth of its disjuncts. -/
def depth : Formula V → ℕ
  | .not A => depth A
  | .or A B => ((disj A ++ disj B).attach.map fun D => depth D.1).foldr max 0 + 1
  | _ => 0
termination_by A => A.size
decreasing_by
  · exact Nat.lt_succ_self _
  · obtain h | h := List.mem_append.1 D.2 <;> have := size_disj_le h <;> simp only [size] <;> omega

/-- The depth that `A` contributes to a disjunction. -/
def asDisjunct (A : Formula V) : ℕ := ((disj A).map depth).foldr max 0 + 1

theorem depth_or (A B : Formula V) : depth (.or A B) = asDisjunct (.or A B) := by
  rw [depth, List.attach_map_val, asDisjunct, disj]

theorem asDisjunct_or (A B : Formula V) : asDisjunct (.or A B) = max (asDisjunct A) (asDisjunct B) := by
  simp only [asDisjunct, disj]
  induction disj A <;> simp only [List.nil_append, List.cons_append, List.map, List.foldr] <;> omega

theorem asDisjunct_not_not (A : Formula V) : asDisjunct A.not.not = asDisjunct A := rfl

theorem asDisjunct_not_or (A B : Formula V) : asDisjunct (A.or B).not = depth (.or A B) + 1 := by
  simp [asDisjunct, disj, depth.eq_1]

theorem depth_translate (A : Formula V) : depth (translate A) = A.alternations := by
  suffices depth (translate A) = (A.pushNot true).depth ∧
      asDisjunct (translate A) = (if (A.pushNot true).isOr then (A.pushNot true).depth else (A.pushNot true).depth + 1) ∧
      asDisjunct (translate A).not = if (A.pushNot true).isAnd then (A.pushNot true).depth else
        (A.pushNot true).depth + 1 from this.1
  have kinds (X Y : Formula V) : (X.or Y).isOr = true ∧ (X.or Y).isAnd = false ∧ (X.and Y).isOr = false ∧
      (X.and Y).isAnd = true :=
    ⟨rfl, rfl, rfl, rfl⟩
  induction A with
  | var | const => simp [translate, asDisjunct, disj, depth, pushNot, literal, Formula.depth, isOr, isAnd]
  | not A ih => simp [translate, depth.eq_1, asDisjunct_not_not, pushNot, pushNot_dual, ih]
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp [translate, depth.eq_1, depth_or, asDisjunct_or, asDisjunct_not_not, asDisjunct_not_or, pushNot, pushNot_dual,
      Formula.depth, kinds, ihA, ihB]

end RandomFrege.Printed
