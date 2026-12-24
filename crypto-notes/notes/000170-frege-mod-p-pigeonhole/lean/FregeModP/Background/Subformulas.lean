import FregeModP.Background.Formulas
/-! # Subformulas, disjuncts and conjuncts, with their sizes and depths -/
namespace FregeModP.Formula
variable {p : ℕ} {V : Type} {s : Bool} {A B C : Formula p V}

/-- The disjuncts of a formula if `s` is true, and its conjuncts otherwise. In both cases one operand with the value
`s` gives that value to the formula. -/
def operands (s : Bool) : Formula p V → List (Formula p V)
  | or A B => if s then A.operands s ++ B.operands s else [or A B]
  | and A B => if s then [and A B] else A.operands s ++ B.operands s
  | A => [A]

def subformulas : Formula p V → List (Formula p V)
  | var v => [var v]
  | const b => [const b]
  | not A => not A :: A.subformulas
  | or A B => or A B :: (A.subformulas ++ B.subformulas)
  | and A B => and A B :: (A.subformulas ++ B.subformulas)
  | mod r args => mod r args :: (args.map subformulas).flatten

theorem operands_true (A : Formula p V) : A.operands true = A.disjuncts := by
  induction A <;> simp [operands, disjuncts, *]

theorem length_operands (s : Bool) (A : Formula p V) : (A.operands s).length ≤ A.size := by
  induction A <;> cases s <;> simp [operands, size] <;> omega

theorem size_le_of_mem_operands (h : C ∈ A.operands s) : C.size ≤ A.size := by
  induction A <;> cases s <;> simp [operands] at h <;> grind [size]

theorem depth_le_of_mem_operands (h : C ∈ A.operands s) : C.depth ≤ A.depth := by
  induction A <;> cases s <;> simp [operands] at h <;> grind [depth]

theorem depth_pos (gate : A.isOr ∨ A.isAnd) : 0 < A.depth := by
  induction A with
  | or A B ih | and A B ih => rw [depth]; grind
  | _ => simp [isOr, isAnd] at gate

/-- The operands of a gate are shallower than the gate. -/
theorem depth_lt_of_mem_operands (gate : if s then A.isOr else A.isAnd) (h : C ∈ A.operands s) :
    C.depth < A.depth := by
  induction A with
  | or A B ihA ihB | and A B ihA ihB =>
    have := @depth_le_of_mem_operands _ _ s A C
    have := @depth_le_of_mem_operands _ _ s B C
    rw [depth]
    cases s <;> first | cases gate; done | (simp [operands] at h; grind)
  | _ => cases s <;> cases gate

theorem mem_subformulas_self (A : Formula p V) : A ∈ A.subformulas := by cases A <;> simp [subformulas]

theorem length_subformulas (A : Formula p V) : A.subformulas.length = A.size := by
  induction A with
  | mod r args ih => simpa [subformulas, size, Function.comp_def] using congrArg List.sum (List.map_congr_left ih)
  | _ => simp [subformulas, size, *]

theorem le_of_mem_subformulas (h : C ∈ A.subformulas) : C.size ≤ A.size ∧ C.depth ≤ A.depth := by
  induction A with
  | mod r args ih =>
    obtain rfl | ⟨A, hA, h⟩ : C = mod r args ∨ ∃ A ∈ args, C ∈ A.subformulas := by simpa [subformulas] using h
    · simp
    · have := ih A hA h
      have := le_sum_map size hA
      have := (foldr_max_le (f := depth) (l := args)).1 le_rfl A hA
      simp only [size, depth]
      omega
  | _ => simp [subformulas] at h <;> grind [size, depth]

end FregeModP.Formula
