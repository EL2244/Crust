import SatTimeSpace.LocalReduction.PathsAsRecords.Conditions
import SatTimeSpace.LocalReduction.PathsAsRecords.Preorder
/-!
# A short path gives a solution

The cells hold the nodes of the input, and the input and the output of each node of the derivation.
Equal trees are given one address, so that the rules can compare trees by their addresses.
-/
namespace SatTimeSpace.Records
open scoped BinaryTree

/-- Addresses below `L` for all trees. One that occurs in the sequence `tree` gets a place where it
occurs. The others are never taken apart, and any address but 0 will do. -/
structure Addresses (tree : ℕ → Tree) (L : ℕ) (cell : Tree → ℕ) : Prop where
  zero_iff : ∀ X, cell X = 0 ↔ X = .nil
  lt : ∀ X, cell X < L
  holds : ∀ i < L, tree (cell (tree i)) = tree i

theorem exists_addresses {tree : ℕ → Tree} {L : ℕ} (zero : tree 0 = .nil) (large : 2 ≤ L) :
    ∃ cell, Addresses tree L cell := by
  have : ∀ X, ∃ k, (k = 0 ↔ X = .nil) ∧ k < L ∧ ∀ i < L, tree i = X → tree k = X := fun X => by
    by_cases nil : X = .nil
    · exact ⟨0, by grind⟩
    by_cases occurs : ∃ i < L, tree i = X
    · obtain ⟨i, _, _⟩ := occurs
      exact ⟨i, by grind⟩
    · exact ⟨1, by grind⟩
  choose cell h using this
  exact ⟨cell, fun X => (h X).1, fun X => (h X).2.1, fun i hi => (h _).2.2 i hi rfl⟩

variable {M : ℕ} {e : Code} (T : Tables M e) (D : ℕ → Node) (cell : Tree → ℕ)

/-- The tree in cell `u`. -/
def treeAt (u : ℕ) : Tree :=
  if u < M then T.node u
  else if (u - M) % 2 = 0 then (D ((u - M) / 2)).input else (D ((u - M) / 2)).output

def partRecord (g : Code) : Record :=
  ⟨2 * M + T.program.index g, 2 * M + T.program.index (left g), 2 * M + T.program.index (right g),
    kind g, 0⟩

def nodeRecord (u : ℕ) (j : Node) : Record :=
  ⟨u, 2 * M + T.program.index j.code, cell j.input, cell j.output, u + j.size⟩

/-- The records of the derivation `D`. -/
def records (u : ℕ) : Record :=
  if u < 2 * M then
    ⟨u, cell (treeAt T D u).left, cell (treeAt T D u).right, min u 1,
      if u < M then cell (T.node u) else 0⟩
  else if u ≤ 3 * M then
    ⟨u, 2 * M + (T.row (u - 2 * M)).2.1, 2 * M + (T.row (u - 2 * M)).2.2, (T.row (u - 2 * M)).1, 0⟩
  else if u < 4 * M then nodeRecord T cell u (D (u - (3 * M + 1)))
  else ⟨0, 0, 0, 0, 0⟩

variable {T D cell} {u : ℕ}

/-! ## Reading the records -/

theorem records_addr (low : u < 4 * M) : (records T D cell u).addr = u := by
  rw [records, ite_eq_left low]
  split_ifs <;> rfl

theorem records_inputCell (low : u < 2 * M) :
    (records T D cell u).inputCell = if u < M then cell (T.node u) else 0 := by
  rw [records, ite_eq_left low]

theorem records_part {g : Code} (part : T.program.IsPart g) :
    records T D cell (2 * M + T.program.index g) = partRecord T g := by
  obtain ⟨small, row, -⟩ := T.program.part g part
  rw [records, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, row, partRecord]

theorem records_node {v : ℕ} (hv : u = 3 * M + 1 + v) (low : u < 4 * M) :
    records T D cell u = nodeRecord T cell u (D v) := by
  rw [records, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left low, hv, Nat.add_sub_cancel_left]

variable (A : Addresses (treeAt T D) (2 * M) cell)
include A

theorem cell_lt (X : Tree) : cell X < 4 * M := by have := A.lt X; omega

theorem records_isPair {X : Tree} (pair : X ≠ .nil) : (records T D cell (cell X)).isPair = 1 := by
  rw [records, ite_eq_left (A.lt X)]
  exact Nat.min_eq_right (Nat.pos_of_ne_zero (mt (A.zero_iff X).1 pair))

theorem records_halves {X : Tree} (i : ℕ) (low : i < 2 * M) (occurs : treeAt T D i = X) :
    cell X.left = (records T D cell (cell X)).hd ∧ cell X.right = (records T D cell (cell X)).tl := by
  subst occurs
  rw [records, ite_eq_left (A.lt _), A.holds i low]
  exact ⟨rfl, rfl⟩

/-! ## They meet the conditions -/

theorem records_below {B n : ℕ} (hD : InPreorder T.program.IsPart D n) (short : n < M)
    (hB : 4 * M < B) (u : ℕ) : (records T D cell u).Below B := by
  have := A.lt
  have := T.program.row_lt (u - 2 * M)
  have : 3 * M < u → u < 4 * M → T.program.index (D (u - (3 * M + 1))).code < M ∧
      u + (D (u - (3 * M + 1))).size ≤ 4 * M := fun _ low => by
    rcases hD (u - (3 * M + 1)) with h | ⟨-, part, _⟩
    · rw [h]; exact ⟨(T.program.part _ T.program.nil).1, low⟩
    · exact ⟨(T.program.part _ part).1, by omega⟩
  unfold records nodeRecord Record.Below
  split_ifs <;> grind

/-- Each node of the input is stored in its cell. -/
theorem cell_condition (low : u < 2 * M) (row : Row) (next : Record) :
    ∃ x y z, x < 4 * M ∧ y < 4 * M ∧ z < 4 * M ∧ Condition M u (T.children u) row
      (records T D cell u) (records T D cell x) (records T D cell y) (records T D cell z) next := by
  have nil := (A.zero_iff _).2 rfl
  have unused : 0 < 4 * M := by omega
  by_cases zero : u = 0
  · subst zero
    refine ⟨0, 0, 0, unused, unused, unused, Condition.zero.2 ?_⟩
    simp only [records, treeAt, ite_eq_left low, ite_eq_left (show 0 < M by omega), T.node_zero]
    exact ⟨nil, nil, rfl, nil⟩
  by_cases pair : u < M ∧ (T.children u).1 = true
  · obtain ⟨hx, hy, split⟩ := T.node_pair u pair.1 pair.2
    obtain ⟨hd, tl⟩ := records_halves A u low (ite_eq_left pair.1)
    have stored : ∀ {v}, v < M → (records T D cell v).inputCell = cell (T.node v) := fun hv =>
      (records_inputCell (by omega)).trans (ite_eq_left hv)
    refine ⟨(T.children u).2.1, (T.children u).2.2, cell (T.node u), by omega, by omega, cell_lt A _,
      (Condition.pair zero pair).2 ⟨records_addr (by omega), records_addr (by omega), ?_⟩⟩
    rw [← hd, ← tl, stored pair.1, stored hx, stored hy, split]
    exact ⟨records_addr (cell_lt A _), rfl, rfl, records_isPair A nofun⟩
  · refine ⟨0, 0, 0, unused, unused, unused, (Condition.nil zero pair low).2 ?_⟩
    rw [records_inputCell low]
    split
    · next input => rw [T.node_nil u input fun h => pair ⟨input, h⟩, nil]
    · rfl

/-- Each step of the derivation is a rule for records. -/
theorem rule_of_follows {j first second : Node} (follows : Follows j first second)
    (fits : u + j.size < 4 * M) {i : ℕ} (low : i + 1 < 2 * M) (input : treeAt T D i = j.input)
    (output : treeAt T D (i + 1) = j.output)
    (place : u + 1 + first.size < 4 * M →
      records T D cell (u + 1 + first.size) = nodeRecord T cell (u + 1 + first.size) second) :
    ∃ y z, y < 4 * M ∧ z < 4 * M ∧ NodeRule u (nodeRecord T cell u j) (partRecord T j.code)
      (nodeRecord T cell (u + 1) first) (records T D cell y) (records T D cell z) := by
  have unused : 0 < 4 * M := by omega
  have addr : ∀ X, (records T D cell (cell X)).addr = cell X := fun X => records_addr (cell_lt A X)
  replace input := records_halves A i (by omega) input
  replace output := records_halves A _ low output
  cases follows with
  | nil kind => exact ⟨0, 0, unused, unused, .nil kind rfl ((A.zero_iff _).2 rfl)⟩
  | id kind => exact ⟨0, 0, unused, unused, .id kind rfl rfl⟩
  | hd kind => exact ⟨0, _, unused, cell_lt A _, .hd kind rfl (addr _) input.1⟩
  | tl kind => exact ⟨0, _, unused, cell_lt A _, .tl kind rfl (addr _) input.2⟩
  | @cons _ _ Y Z m n kind =>
    dsimp only at fits place
    refine ⟨u + 1 + n, cell (Y △ Z), by omega, cell_lt A _, ?_⟩
    rw [place (by omega)]
    exact .cons kind ⟨rfl, rfl, output.1, rfl⟩
      ⟨rfl, rfl, output.2, show u + 1 + n + m = u + (m + n + 1) by omega⟩ (addr _)
      (records_isPair A nofun)
  | @comp _ _ _ _ m n kind =>
    dsimp only at fits place
    refine ⟨u + 1 + n, 0, by omega, unused, ?_⟩
    rw [place (by omega)]
    exact .comp kind ⟨rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl, show u + 1 + n + m = u + (m + n + 1) by omega⟩
  | @caseNil _ X _ n _ kind nil =>
    exact ⟨0, cell X, unused, cell_lt A _, .caseNil kind (addr _)
      (input.1.symm.trans ((A.zero_iff _).2 nil)) ⟨rfl, rfl, rfl, Nat.add_right_comm u 1 n⟩⟩
  | @casePair _ X _ n _ kind pair =>
    exact ⟨cell X.left, cell X, cell_lt A _, cell_lt A _, .casePair kind (addr _)
      ((addr _).trans input.1) (records_isPair A pair) ⟨rfl, rfl, rfl, Nat.add_right_comm u 1 n⟩⟩

theorem node_condition {n : ℕ} (hD : InPreorder T.program.IsPart D n) (short : 2 * n + 2 ≤ M)
    (high : 3 * M < u) (low : u < 4 * M) (children : Children) (row : Row) :
    ∃ x y z, x < 4 * M ∧ y < 4 * M ∧ z < 4 * M ∧ Condition M u children row (records T D cell u)
      (records T D cell x) (records T D cell y) (records T D cell z) (records T D cell (u + 1)) := by
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show 3 * M + 1 ≤ u from high)
  simp only [Condition.node high, records_node hv low]
  rcases hD v with padded | ⟨follows, part, size⟩
  · have := (T.program.part _ T.program.nil).1
    have nil := (A.zero_iff _).2 rfl
    refine ⟨2 * M + T.program.index .nil, 0, 0, by omega, by omega, by omega, ?_⟩
    rw [padded, records_part T.program.nil]
    split
    · exact ⟨rfl, rfl, rfl, nil⟩
    · exact ⟨rfl, .nil (.inl rfl) rfl nil⟩
  · have := (T.program.part _ part).1
    have := T.large
    obtain ⟨y, z, hy, hz, rule⟩ := rule_of_follows A (u := u) (i := M + 2 * v) follows (by omega)
      (by omega) (by rw [treeAt, ite_eq_right (by omega), ite_eq_left (by omega)]; congr 2; omega)
      (by rw [treeAt, ite_eq_right (by omega), ite_eq_right (by omega)]; congr 2; omega) (records_node (by omega))
    refine ⟨2 * M + T.program.index (D v).code, y, z, by omega, hy, hz, ?_⟩
    rw [ite_eq_right (by omega), records_part part,
      records_node (u := u + 1) (v := v + 1) (by omega) (by omega)]
    exact ⟨rfl, rule⟩

omit A in
theorem exists_solution (T : Tables M e) {B t : ℕ} {y : Tree} (hB : 4 * M < B) (short : 8 * t ≤ M)
    (path : Eval e (T.node 3) y t) : ∃ F, Solution (4 * M) B T.Condition F := by
  have := T.large
  obtain ⟨D, n, size, hD, top, -⟩ := Derivation.of_eval (IsPart := T.program.IsPart)
    (fun {c} h => (T.program.part c h).2.2) path T.program.whole.1
    (fun _ => padding) 0 fun _ => .inl rfl
  obtain ⟨cell, A⟩ := exists_addresses (tree := treeAt T D) (L := 2 * M)
    ((ite_eq_left (by omega)).trans T.node_zero) (by omega)
  refine ⟨records T D cell, records_below A hD (by omega) hB, fun u low => ?_⟩
  simp only [Tables.Condition, records_addr low, true_and]
  by_cases isCell : u < 2 * M
  · exact cell_condition A isCell ..
  rcases Nat.lt_trichotomy u (3 * M) with isPart | rfl | isNode
  · refine ⟨u, u, u, low, low, low, (Condition.part (by omega) isPart).2 ?_⟩
    rw [records, ite_eq_right isCell, ite_eq_left (by omega)]
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨3, _, _, by omega, low, low, (Condition.start (by omega)).2 ?_⟩
    rw [records_node (u := 3 * M + 1) (v := 0) rfl (by omega), top, records_inputCell (by omega),
      ite_eq_left (by omega)]
    exact ⟨congrArg (2 * M + ·) T.program.whole.2, records_addr (by omega), rfl⟩
  · exact node_condition A hD (by omega) isNode low ..

end SatTimeSpace.Records
