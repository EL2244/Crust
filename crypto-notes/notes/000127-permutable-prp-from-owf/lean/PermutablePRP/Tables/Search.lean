import PermutablePRP.Tables.Bijection

/-!
# Following one dot (Lemma 7.6)

The computation of `π x` is a binary search for the dot in row `x`. It draws only the tables of the rectangles that contain
this dot, and these include their own parents. The inverse is the same search for the transposed rule.
-/

noncomputable section
namespace PermutablePRP

/-- The tables that have been drawn so far, newest first. -/
abbrev Drawn : Type := List (Rect × Table)

/-- The counts that are known from the outset or from the tables drawn. -/
def known (N : ℕ) (drawn : Drawn) : Word → Word → ℕ
  | u, [] => size N u
  | [], v => size N v
  | a :: u, b :: v => ((drawn.lookup (u, v)).getD ⟨0, 0, 0, 0⟩).entry a b

namespace Rule
variable (rule : Rule) (N : ℕ)

/-- Draws one more table, with the margins that its parents pass down. This is the only use of the rule. -/
def draw (r : Rect) (drawn : Drawn) : Drawn := (r, rule.table r (marginsAt (known N drawn) r)) :: drawn

/-- The dot in row `x` is known to lie in the columns `v`. We draw the tables of ever thinner strips of these columns, until
one has row `x` as one of its two rows and so gives the next bit. -/
def nextBit (x : Word) : Word × Drawn → Word × Drawn := fun (v, drawn) =>
  let drawn := (strips x v).foldr (rule.draw N) drawn
  (decide (known N drawn x (true :: v) = 1) :: v, drawn)

/-- The column of the dot in row `x`, and all the tables that were drawn to find it. -/
def search (x : Word) : Word × Drawn := (rule.nextBit N x)^[width N] ([], [])

/-- The tables that Construction 7.3 gives to the rectangles `l`. -/
def tablesOn (l : List Rect) : Drawn := l.map fun r => (r, tableAt (rule.counts N) r)

variable {N}

theorem known_tablesOn {l : List Rect} {u v : Word} (h : ∀ a u' b v', u = a :: u' → v = b :: v' → (u', v') ∈ l) :
    known N (rule.tablesOn N l) u v = rule.counts N u v := by
  rcases v with _ | ⟨b, v⟩
  · simp [known]
  rcases u with _ | ⟨a, u⟩
  · simp [known]
  simp [known, tablesOn, List.lookup_graph _ (h a u b v rfl rfl)]

/-- The parents of each strip have been drawn before it, so it gets the right table. -/
theorem draw_strips {u x : Word} (h : u <:+ x) (v : Word) :
    (strips u v).foldr (rule.draw N) (rule.tablesOn N (around x v)) = rule.tablesOn N (strips u v ++ around x v) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have wider (c : Bool) := rule.known_tablesOn (N := N) (l := strips u v ++ around x v) (u := c :: u) (v := v) <| by
      rintro _ _ b v ⟨⟩ rfl
      exact List.mem_append_right _ (mem_around.2 ⟨mem_prefixes_iff_exists.2 ⟨a, h⟩, mem_prefixes_cons.2 List.suffix_rfl⟩)
    have taller (c : Bool) := rule.known_tablesOn (N := N) (l := strips u v ++ around x v) (u := u) (v := c :: v) <| by
      rintro b u _ _ rfl ⟨⟩
      simp [strips_cons]
    rw [strips_cons, List.foldr_cons, ih ((List.suffix_cons a u).trans h)]
    simp only [draw, marginsAt, wider, taller]
    exact congrArg (fun T => ((u, v), T) :: _) (rule.tableAt_counts (u, v)).symm

theorem known_around (u v : Word) : known N (rule.tablesOn N (around u v)) u v = rule.counts N u v :=
  rule.known_tablesOn (by rintro a u b v rfl rfl; simp [around_cons, strips_cons])

theorem read_bit {x : Fin N} {b : Bool} {v : Word} (h : b :: v <:+ word (rule.perm N x)) :
    decide (known N (rule.tablesOn N (strips (word x) v ++ around (word x) v)) (word x) (true :: v) = 1) = b := by
  have bit : true :: v <:+ word (rule.perm N x) ↔ b = true :=
    ⟨fun h' => by simpa using (List.suffix_of_suffix_length_le h h' le_rfl).eq_of_length rfl, fun e => e ▸ h⟩
  rw [← around_cons _ true, known_around, ← rule.count_perm (by simp) (by simpa using h.length_le), count_word]
  simp [bit]

theorem iterate_nextBit {x : Fin N} {v : Word} (h : v <:+ word (rule.perm N x)) :
    (rule.nextBit N (word x))^[v.length] ([], []) = (v, rule.tablesOn N (around (word x) v)) := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    rw [List.length_cons, Function.iterate_succ_apply', ih ((List.suffix_cons b v).trans h)]
    simp only [nextBit, rule.draw_strips List.suffix_rfl, rule.read_bit h, around_cons]

/-- **Lemma 7.6.** The search finds `π x`, and it draws exactly the tables of the rectangles that contain the dot. -/
theorem search_eq (x : Fin N) : rule.search N (word x) =
    (word (rule.perm N x), rule.tablesOn N (around (word x) (word (rule.perm N x)))) := by
  simpa only [length_word, search] using rule.iterate_nextBit (x := x) List.suffix_rfl

/-- There are `n²` of them. -/
theorem length_search (x : Fin N) : (rule.search N (word x)).2.length = width N ^ 2 := by
  simp [search_eq, tablesOn, length_around, sq]

end Rule
end PermutablePRP
