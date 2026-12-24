import SatTimeSpace.LocalReduction.PathsAsRecords.Conditions
/-!
# The conditions as lists of equations

An equation (0, j, v) says that word `j` is `v`, and (1, j, k) that it equals word `k`. The equations
(3, j, v) and (2, j, k) say the same of word `j` of the next unit. Words 0 to 4 are the record that the
unit writes, and those from 5, 10 and 15 on are the records that it reads.

The tables need not be read: `rules_iff` shows that they say what `Condition` says.
-/
namespace SatTimeSpace.Records

/-- The rules for nodes without premises. -/
def leafRules : List (List Equation) :=
  [[(1, 5, 1), (0, 8, 0), (0, 3, 0)],
   [(1, 5, 1), (0, 8, 4), (0, 3, 0)],
   [(1, 5, 1), (0, 8, 1), (1, 3, 2)],
   [(1, 5, 1), (0, 8, 2), (1, 15, 2), (1, 3, 16)],
   [(1, 5, 1), (0, 8, 3), (1, 15, 2), (1, 3, 17)]]

/-- The rules for nodes with premises. -/
def innerRules : List (List Equation) :=
  [[(1, 5, 1), (0, 8, 5), (2, 1, 6), (2, 2, 2), (2, 3, 16), (2, 4, 10), (1, 11, 7), (1, 12, 2),
     (1, 13, 17), (1, 14, 4), (1, 15, 3), (0, 18, 1)],
   [(1, 5, 1), (0, 8, 4), (2, 1, 6), (2, 2, 2), (2, 3, 16), (2, 4, 10), (1, 11, 7), (1, 12, 2),
     (1, 13, 17), (1, 14, 4), (1, 15, 3), (0, 18, 1)],
   [(1, 5, 1), (0, 8, 6), (2, 1, 7), (2, 2, 2), (2, 3, 12), (2, 4, 10), (1, 11, 6), (1, 13, 3),
     (1, 14, 4)],
   [(1, 5, 1), (0, 8, 7), (1, 15, 2), (0, 16, 0), (2, 1, 6), (2, 2, 2), (2, 3, 3), (2, 4, 4)],
   [(1, 5, 1), (0, 8, 7), (1, 15, 2), (1, 10, 16), (0, 13, 1), (2, 1, 7), (2, 2, 2), (2, 3, 3),
     (2, 4, 4)]]

def unitRules (M u : ℕ) (children : Children) (row : Row) : List (List Equation) :=
  if u = 0 then [[(0, 1, 0), (0, 2, 0), (0, 3, 0), (0, 4, 0)]]
  else if u < M ∧ children.1 = true then
    [[(0, 5, children.2.1), (0, 10, children.2.2), (1, 15, 4), (1, 16, 9), (1, 17, 14), (0, 18, 1)]]
  else if u < 2 * M then [[(0, 4, 0)]]
  else if u < 3 * M then [[(0, 1, 2 * M + row.2.1), (0, 2, 2 * M + row.2.2), (0, 3, row.1)]]
  else if u = 3 * M then [[(3, 1, 2 * M), (0, 5, 3), (2, 2, 9)]]
  else if u + 1 = 4 * M then [[(0, 4, u + 1), (1, 5, 1), (0, 8, 0), (0, 3, 0)]]
  else leafRules.map (fun r => (0, 4, u + 1) :: r) ++ innerRules

/-- Every rule also says that the record has the address `u`. -/
def rulesOf (M u : ℕ) (children : Children) (row : Row) : List (List Equation) :=
  (unitRules M u children row).map fun r => (0, 0, u) :: r

theorem common_equation {l : List (List Equation)} {q : Equation} {P : Equation → Prop} :
    (∃ r ∈ l.map (fun r => q :: r), ∀ x ∈ r, P x) ↔ P q ∧ ∃ r ∈ l, ∀ x ∈ r, P x := by
  simp only [List.mem_map, exists_exists_and_eq_and, List.forall_mem_cons]
  simp only [and_left_comm (b := P q), exists_and_left]

theorem rules_iff (M u : ℕ) (children : Children) (row : Row) (val : ℕ → ℕ → ℕ) :
    (∃ r ∈ rulesOf M u children row, ∀ q ∈ r, Equation.Holds val u q) ↔
      (recordAt (val u) 0).addr = u ∧
        Condition M u children row (recordAt (val u) 0) (recordAt (val u) 5) (recordAt (val u) 10)
          (recordAt (val u) 15) (recordAt (val (u + 1)) 0) := by
  rw [rulesOf, common_equation]
  refine and_congr Iff.rfl ?_
  unfold unitRules Condition
  repeat' split
  all_goals
    simp only [leafRules, innerRules, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      forall_eq_or_imp, forall_eq]
  iterate 6 exact Iff.rfl
  constructor
  · rintro (⟨after, part, kind, out⟩ | ⟨after, part, kind, out⟩ | ⟨after, part, kind, out⟩ |
      ⟨after, part, kind, cell, out⟩ | ⟨after, part, kind, cell, out⟩ |
      ⟨part, kind, a, b, c, d, a', b', c', d', cell, mark⟩ |
      ⟨part, kind, a, b, c, d, a', b', c', d', cell, mark⟩ | ⟨part, kind, a, b, c, d, a', c', d'⟩ |
      ⟨part, kind, cell, head, a, b, c, d⟩ | ⟨part, kind, cell, head, mark, a, b, c, d⟩)
    · exact ⟨part, .nil (.inl kind) after out⟩
    · exact ⟨part, .nil (.inr kind) after out⟩
    · exact ⟨part, .id kind after out⟩
    · exact ⟨part, .hd kind after cell out⟩
    · exact ⟨part, .tl kind after cell out⟩
    · exact ⟨part, .cons (.inl kind) ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ cell mark⟩
    · exact ⟨part, .cons (.inr kind) ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ cell mark⟩
    · exact ⟨part, .comp kind ⟨a, b, c, d⟩ ⟨a', rfl, c', d'⟩⟩
    · exact ⟨part, .caseNil kind cell head ⟨a, b, c, d⟩⟩
    · exact ⟨part, .casePair kind cell head mark ⟨a, b, c, d⟩⟩
  · rintro ⟨part, rule⟩
    rcases rule with ⟨_ | _⟩ | _ | _ | _ | ⟨_ | _, ⟨⟩, ⟨⟩⟩ | ⟨_, ⟨⟩, ⟨⟩⟩ | ⟨_, _, _, ⟨⟩⟩ |
        ⟨_, _, _, _, ⟨⟩⟩ <;>
      repeat first | (left; and_intros <;> with_unfolding_all assumption) | right
    and_intros <;> assumption

theorem rules_wellFormed {M u w : ℕ} {children : Children} {row : Row} (large : 8 ≤ M)
    (wide : 4 * M < 2 ^ w) (hu : u < 4 * M)
    (children_lt : u < M → children.1 = true → children.2.1 < M ∧ children.2.2 < M)
    (row_lt : row.1 < M ∧ row.2.1 < M ∧ row.2.2 < M) : WellFormed w (rulesOf M u children row) := by
  unfold WellFormed Equation.Ok rulesOf unitRules
  generalize 2 ^ w = B at wide
  by_cases pair : u < M ∧ children.1 = true
  · have := children_lt pair.1 pair.2
    rw [ite_eq_left pair]
    split <;> simp [-Prod.forall] <;> omega
  · rw [ite_eq_right pair]
    repeat' split
    all_goals simp [-Prod.forall, leafRules, innerRules]; and_intros <;> omega

end SatTimeSpace.Records
