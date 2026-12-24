import SatTimeSpace.LocalReduction.PathsAsRecords.Conditions
/-!
# A solution describes a path

The premises of a node come later than the node. So, by induction from the last unit downwards, what
every node says is true.
-/
namespace SatTimeSpace.Records
open scoped BinaryTree

/-- The tree is stored at the address `x`. -/
def Stored (F : ℕ → Record) : Tree → ℕ → Prop
  | .nil, x => x = 0
  | .node _ X Y, x => x ≠ 0 ∧ Stored F X (F x).hd ∧ Stored F Y (F x).tl

variable {M B : ℕ} {e : Code} {T : Tables M e} {F : ℕ → Record}

/-- What the node at `u` says is true, if its program and its input are genuine. -/
structure TrueNode (T : Tables M e) (F : ℕ → Record) (u : ℕ) : Prop where
  forward : u < (F u).after
  yields : ∀ g X, T.program.IsPart g → (F u).program = 2 * M + T.program.index g →
    Stored F X (F u).input → ∃ Y, Stored F Y (F u).output ∧ Yields g X Y

theorem TrueNode.apply {u program input output after : ℕ} {g : Code} {X : Tree}
    (h : TrueNode T F u) (record : (F u).Is program input output after)
    (part : T.program.IsPart g ∧ program = 2 * M + T.program.index g) (stored : Stored F X input) :
    ∃ Y, Stored F Y output ∧ Yields g X Y :=
  record.output ▸ h.yields g X part.1 (record.program.trans part.2) (record.input.symm ▸ stored)

namespace Solution
variable (sol : Solution (4 * M) B T.Condition F)
include sol

/-- A record that is read is the one at its address. -/
theorem reads (u : ℕ) (hu : u < 4 * M) :
    ∃ x y z, y < 4 * M ∧ (F x).addr = x ∧ (F y).addr = y ∧ (F z).addr = z ∧
      Condition M u (T.children u) (T.row (u - 2 * M)) (F u) (F x) (F y) (F z) (F (u + 1)) := by
  have addr : ∀ u < 4 * M, (F u).addr = u := fun u hu =>
    let ⟨_, _, _, _, _, _, h⟩ := sol.2 u hu
    h.1
  obtain ⟨x, y, z, hx, hy, hz, h⟩ := sol.2 u hu
  exact ⟨x, y, z, hy, addr x hx, addr y hy, addr z hz, h.2⟩

/-! ## Trees -/

theorem cell_zero : (F 0).hd = 0 ∧ (F 0).tl = 0 ∧ (F 0).isPair = 0 ∧ (F 0).inputCell = 0 :=
  let ⟨_, _, _, _, _, _, _, h⟩ := sol.reads 0 (by have := T.large; omega)
  Condition.zero.1 h

theorem ne_zero {x : ℕ} (mark : (F x).isPair = 1) : x ≠ 0 := by
  rintro rfl
  exact absurd (sol.cell_zero.2.2.1.symm.trans mark) (by decide)

theorem halves {x : ℕ} : ∀ {X}, Stored F X x → Stored F X.left (F x).hd ∧ Stored F X.right (F x).tl
  | .nil, (h : x = 0) => h ▸ ⟨sol.cell_zero.1, sol.cell_zero.2.1⟩
  | .node .., h => h.2

/-! ## The input and the program -/

theorem input_stored (X : Tree) : ∀ u < M, T.node u = X → Stored F X (F u).inputCell := by
  induction X with
  | nil =>
    intro u hu nil
    by_cases zero : u = 0
    · exact zero ▸ sol.cell_zero.2.2.2
    obtain ⟨_, _, _, -, -, -, -, h⟩ := sol.reads u (by omega)
    exact (Condition.nil zero
      (fun pair => nomatch nil.symm.trans (T.node_pair u hu pair.2).2.2) (by omega)).1 h
  | node _ X Y ihX ihY =>
    intro u hu cons
    have nonzero : u ≠ 0 := by rintro rfl; simp [T.node_zero] at cons
    have pair : (T.children u).1 = true := by by_contra no; simp [T.node_nil u hu no] at cons
    obtain ⟨hX, hY, split⟩ := T.node_pair u hu pair
    obtain ⟨-, isX, isY⟩ := BinaryTree.node.inj (split.symm.trans cons)
    obtain ⟨x, y, z, -, hx, hy, hz, h⟩ := sol.reads u (by omega)
    rw [Condition.pair nonzero ⟨hu, pair⟩, hx, hy, hz] at h
    obtain ⟨rfl, rfl, rfl, hd, tl, mark⟩ := h
    exact ⟨sol.ne_zero mark, hd ▸ ihX _ hX isX, tl ▸ ihY _ hY isY⟩

theorem part_stored {g : Code} {x : ℕ} (part : T.program.IsPart g)
    (hx : x = 2 * M + T.program.index g) : (F x).kind = kind g ∧
      (T.program.IsPart (left g) ∧ (F x).left = 2 * M + T.program.index (left g)) ∧
      (T.program.IsPart (right g) ∧ (F x).right = 2 * M + T.program.index (right g)) := by
  obtain ⟨small, row, hleft, hright⟩ := T.program.part g part
  obtain ⟨_, _, _, -, -, -, -, h⟩ := sol.reads x (by omega)
  rw [Condition.part (by omega) (by omega), show x - 2 * M = T.program.index g by omega, row] at h
  exact ⟨h.2.2, ⟨hleft, h.1⟩, hright, h.2.1⟩

/-! ## The nodes -/

/-- Each rule for records is a rule of `Eval`. -/
theorem true_of_rule {u y z : ℕ} (hy : (F y).addr = y) (hz : (F z).addr = z)
    (rule : NodeRule u (F u) (F (F u).program) (F (u + 1)) (F y) (F z))
    (first : TrueNode T F (u + 1)) (later : u < y → TrueNode T F y) : TrueNode T F u := by
  have := first.forward
  have second : (F (u + 1)).after = (F y).addr → TrueNode T F y := fun _ => later (by omega)
  refine ⟨?_, fun g X part program stored => ?_⟩
  · cases rule with
    | cons _ h₁ h₂ | comp _ h₁ h₂ =>
      have := h₁.after; have := h₂.after; have := (second h₁.after).forward; omega
    | caseNil _ _ _ h₁ | casePair _ _ _ _ h₁ => have := h₁.after; omega
    | _ => omega
  obtain ⟨same, hleft, hright⟩ := sol.part_stored part program
  obtain ⟨head, tail⟩ := sol.halves stored
  cases rule with
  | nil kind _ out => exact ⟨.nil, out, .nil (same ▸ kind)⟩
  | id kind _ out => exact ⟨X, out ▸ stored, .id (same ▸ kind)⟩
  | hd kind _ cell out => exact ⟨X.left, by rwa [out, ← hz, cell], .hd (same ▸ kind)⟩
  | tl kind _ cell out => exact ⟨X.right, by rwa [out, ← hz, cell], .tl (same ▸ kind)⟩
  | cons kind h₁ h₂ cell mark =>
    obtain ⟨Y, hY, yieldsY⟩ := first.apply h₁ hleft stored
    obtain ⟨Z, hZ, yieldsZ⟩ := (second h₁.after).apply h₂ hright stored
    rw [← cell, hz]
    exact ⟨Y △ Z, ⟨sol.ne_zero mark, hY, hZ⟩, .cons (same ▸ kind) yieldsY yieldsZ⟩
  | comp kind h₁ h₂ =>
    obtain ⟨Y, hY, yieldsY⟩ := first.apply h₁ hright stored
    obtain ⟨Z, hZ, yieldsZ⟩ := (second h₁.after).apply h₂ hleft hY
    exact ⟨Z, hZ, .comp (same ▸ kind) yieldsY yieldsZ⟩
  | caseNil kind cell zero h₁ =>
    obtain ⟨Y, hY, yields⟩ := first.apply h₁ hleft stored
    rw [← cell, hz, zero] at head
    refine ⟨Y, hY, .caseNil (same ▸ kind) ?_ yields⟩
    cases h : X.left with
    | nil => rfl
    | node => rw [h] at head; exact absurd rfl head.1
  | casePair kind cell next mark h₁ =>
    obtain ⟨Y, hY, yields⟩ := first.apply h₁ hright stored
    refine ⟨Y, hY, .casePair (same ▸ kind) (fun nil => ?_) yields⟩
    rw [← cell, hz, ← next, hy, nil] at head
    exact sol.ne_zero mark head

theorem true_node (u : ℕ) (high : 3 * M < u) (low : u < 4 * M) : TrueNode T F u := by
  obtain ⟨x, y, z, bound, hx, hy, hz, h⟩ := sol.reads u low
  rw [Condition.node high, hx] at h
  split at h
  · obtain ⟨after, rfl, kind, out⟩ := h
    exact ⟨by omega, fun g X part program _ =>
      ⟨.nil, out, .nil (.inl ((sol.part_stored part program).1.symm.trans kind))⟩⟩
  · obtain ⟨rfl, rule⟩ := h
    exact sol.true_of_rule hy hz rule (true_node (u + 1) (by omega) (by omega))
      fun _ => true_node y (by omega) bound
termination_by 4 * M - u

/-- The first node says that the program stops on the input. -/
theorem stops : ∃ y t, Eval e (T.node 3) y t := by
  have := T.large
  obtain ⟨x, _, _, -, hx, -, -, h⟩ := sol.reads (3 * M) (by omega)
  rw [Condition.start (by omega), hx] at h
  obtain ⟨program, rfl, input⟩ := h
  obtain ⟨Y, -, yields⟩ := (sol.true_node (3 * M + 1) (by omega) (by omega)).yields e (T.node 3)
    T.program.whole.1 (by rw [T.program.whole.2]; exact program)
    (input ▸ sol.input_stored _ 3 (by omega) rfl)
  exact ⟨Y, yields⟩

end Solution
end SatTimeSpace.Records
