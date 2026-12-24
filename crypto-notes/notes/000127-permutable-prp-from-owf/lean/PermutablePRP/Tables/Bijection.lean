import PermutablePRP.Tables.Counts

/-!
# Any choice of tables gives a permutation (Construction 7.3 and Lemma 7.4)

We now choose the tables first, from large rectangles to small, and obtain the permutation from them. A table inherits its
margins from its two parents, the rectangle twice as wide and the one twice as tall.
-/

noncomputable section
namespace PermutablePRP
open Equiv Finset

/-- A rule makes the one choice that each rectangle needs: given the margins, it names the top left entry of the table. -/
abbrev Rule : Type := Rect → Margins → ℕ

variable {N : ℕ} {u v x y : Word} {r : Rect}

/-- The rectangles `(u, v)` in which `u` is a proper prefix of `x`, thinnest first. -/
def strips (x v : Word) : List Rect := (prefixes x).map fun u => (u, v)

/-- The paper's `W({x}, {y})`: the rectangles, one of each shape, whose tables count the cell `(x, y)`. Each comes before
its parents. -/
def around (x y : Word) : List Rect := (prefixes y).flatMap (strips x)

theorem mem_around : r ∈ around x y ↔ r.1 ∈ prefixes x ∧ r.2 ∈ prefixes y := by
  simp only [around, strips, List.mem_flatMap, List.mem_map]
  grind

theorem strips_cons (a : Bool) (u v : Word) : strips (a :: u) v = (u, v) :: strips u v := by simp [strips, prefixes_cons]

theorem around_cons (x : Word) (b : Bool) (v : Word) : around x (b :: v) = strips x v ++ around x v := by
  simp [around, prefixes_cons]

theorem length_around (x y : Word) : (around x y).length = x.length * y.length := by simp [around, strips, mul_comm]

theorem mem_rects_of_mem_around (h : r ∈ around x y) (hx : x.length ≤ width N) (hy : y.length ≤ width N) : r ∈ rects N := by
  simp only [mem_around, mem_prefixes] at h
  exact mem_rects.2 (by omega)

namespace Rule
variable (rule : Rule) {rule' : Rule} {π : Perm (Fin N)}

/-- The table that the rule chooses for the rectangle `r`, if its margins are `m`. -/
def table (r : Rect) (m : Margins) : Table := m.table (rule r m)

/-- **Construction 7.3.** -/
def counts (N : ℕ) : Word → Word → ℕ
  | u, [] => size N u
  | [], v => size N v
  | a :: u, b :: v => (rule.table (u, v)
      ⟨counts N (false :: u) v, counts N (true :: u) v, counts N u (false :: v), counts N u (true :: v)⟩).entry a b
termination_by u v => u.length + v.length

@[simp] theorem counts_nil_right (u : Word) : rule.counts N u [] = size N u := by rw [counts]

@[simp] theorem counts_nil_left (v : Word) : rule.counts N [] v = size N v := by cases v <;> simp [counts]

theorem counts_cons (a b : Bool) (u v : Word) :
    rule.counts N (a :: u) (b :: v) = (rule.table (u, v) (marginsAt (rule.counts N) (u, v))).entry a b := by
  rw [counts, marginsAt]

theorem tableAt_counts (r : Rect) : tableAt (rule.counts N) r = rule.table r (marginsAt (rule.counts N) r) := by
  simp only [tableAt, counts_cons]
  rfl

/-- The parents agree on the total, so the construction never gets stuck. -/
theorem margins_tableAt_counts (u v : Word) (hu : u.length < width N) (hv : v.length < width N) :
    (tableAt (rule.counts N) (u, v)).margins = marginsAt (rule.counts N) (u, v) := by
  have rows : rule.counts N (false :: u) v + rule.counts N (true :: u) v = rule.counts N u v := by
    match v, hv with
    | [], _ => simpa using splits_size u hu
    | b :: v, hv =>
      have parent := Margins.ext_iff.1 (margins_tableAt_counts u v hu (Nat.lt_of_succ_lt hv))
      cases b
      exacts [parent.2.2.1, parent.2.2.2]
  have columns : rule.counts N u (false :: v) + rule.counts N u (true :: v) = rule.counts N u v := by
    match u, hu with
    | [], _ => simpa using splits_size v hv
    | a :: u, hu =>
      have parent := Margins.ext_iff.1 (margins_tableAt_counts u v (Nat.lt_of_succ_lt hu) hv)
      cases a
      exacts [parent.1, parent.2.1]
  rw [tableAt_counts]
  exact Margins.Balanced.margins_table (m := marginsAt _ (u, v)) (rows.trans columns.symm) _
termination_by u.length + v.length

theorem consistent_counts : Consistent N (rule.counts N) where
  rows v hv u hu := by
    rcases v with _ | ⟨_ | _, v⟩
    · simpa using splits_size u hu
    · exact congrArg Margins.s₀ (rule.margins_tableAt_counts u v hu hv)
    · exact congrArg Margins.s₁ (rule.margins_tableAt_counts u v hu hv)
  columns u hu v hv := by
    rcases u with _ | ⟨_ | _, u⟩
    · simpa using splits_size v hv
    · exact congrArg Margins.r₀ (rule.margins_tableAt_counts u v hu hv)
    · exact congrArg Margins.r₁ (rule.margins_tableAt_counts u v hu hv)
  fullWidth := rule.counts_nil_right
  fullHeight := rule.counts_nil_left

/-- The permutation whose tables the rule chooses. -/
def perm (N : ℕ) : Perm (Fin N) := (rule.consistent_counts (N := N)).exists_perm.choose

theorem count_perm (hu : u.length ≤ width N) (hv : v.length ≤ width N) : count (rule.perm N) u v = rule.counts N u v :=
  rule.consistent_counts.exists_perm.choose_spec u v hu hv

theorem tableAt_perm (hr : r ∈ rects N) : tableAt (count (rule.perm N)) r = tableAt (rule.counts N) r := by
  have ⟨hu, hv⟩ := mem_rects.1 hr
  ext <;> exact rule.count_perm hu hv

theorem marginsAt_perm (hr : r ∈ rects N) : marginsAt (count (rule.perm N)) r = marginsAt (rule.counts N) r := by
  rw [← (consistent_count _).margins_tableAt hr, rule.tableAt_perm hr, rule.consistent_counts.margins_tableAt hr]

theorem perm_apply_eq_iff {x y : Fin N} : rule.perm N x = y ↔ rule.counts N (word x) (word y) = 1 := by
  rw [← rule.count_perm (by simp) (by simp), count_word, eq_comm]
  simp [suffix_word_of_length]

/-- **Lemma 7.4.** A permutation arises exactly if its own table is chosen at every step. -/
theorem perm_eq_iff : rule.perm N = π ↔ ∀ r ∈ rects N, rule.table r (marginsAt (count π) r) = tableAt (count π) r := by
  refine ⟨fun h r hr => ?_, fun h => ?_⟩
  · rw [← h, rule.tableAt_perm hr, rule.marginsAt_perm hr, tableAt_counts]
  have same (u v : Word) (hu : u.length ≤ width N) (hv : v.length ≤ width N) : rule.counts N u v = count π u v := by
    fun_induction rule.counts N u v with
    | case1 u => exact ((consistent_count π).fullWidth u).symm
    | case2 v => exact ((consistent_count π).fullHeight v).symm
    | case3 a u b v top bottom left right =>
      have hu' := Nat.le_of_succ_le hu
      have hv' := Nat.le_of_succ_le hv
      rw [top hu hv', bottom hu hv', left hu' hv, right hu' hv]
      exact (congrArg (·.entry a b) (h (u, v) (mem_rects.2 ⟨hu, hv⟩))).trans (entry_tableAt ..)
  exact Equiv.ext fun x => rule.perm_apply_eq_iff.2 (by simp [same, count_word])

variable {rule}

/-- A count depends only on the choices for the rectangles around it. -/
theorem counts_congr (h : ∀ r ∈ around u v, rule' r = rule r) : rule'.counts N u v = rule.counts N u v := by
  fun_induction rule.counts N u v with
  | case1 u => simp
  | case2 v => simp
  | case3 a u b v top bottom left right =>
    simp only [mem_around, prefixes_cons, List.mem_cons] at h top bottom left right
    rw [counts, top (by grind), bottom (by grind), left (by grind), right (by grind), table, table, h _ (by simp)]

/-- A value depends only on the choices for the rectangles that contain its dot. -/
theorem perm_apply_congr {x : Fin N} (h : ∀ r ∈ around (word x) (word (rule.perm N x)), rule' r = rule r) :
    rule'.perm N x = rule.perm N x :=
  rule'.perm_apply_eq_iff.2 ((counts_congr h).trans (rule.perm_apply_eq_iff.1 rfl))

variable (rule)

/-- The same choices, with rows and columns exchanged. -/
def transpose : Rule := fun r m => rule (r.2, r.1) ⟨m.s₀, m.s₁, m.r₀, m.r₁⟩

theorem perm_transpose : rule.transpose.perm N = (rule.perm N).symm := by
  refine rule.transpose.perm_eq_iff.2 fun r hr => ?_
  have hr' : (r.2, r.1) ∈ rects N := mem_rects.2 (mem_rects.1 hr).symm
  have flip {m : Margins} {z : ℕ} {T : Table} (balanced : m.Balanced) (h : m.table z = T) :
      Margins.table ⟨m.s₀, m.s₁, m.r₀, m.r₁⟩ z = ⟨T.t₀₀, T.t₁₀, T.t₀₁, T.t₁₁⟩ := by
    unfold Margins.Balanced at balanced
    simp only [← h, Margins.table, show m.s₀ - m.r₁ = m.r₀ - m.s₁ by omega, min_comm m.s₀]
    generalize max (m.r₀ - m.s₁) _ = z
    exact congrArg _ (by omega)
  simp only [marginsAt, tableAt, count_symm]
  exact flip ((consistent_count _).balanced hr') (rule.perm_eq_iff.1 rfl _ hr')

end Rule
end PermutablePRP
