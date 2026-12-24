import ThreeXors.PublicKeys.PathHiding.TreePrograms

/-! # Simulating an encoding from a co-path

The punctured form of a tree program (`Program.punctured`) is mentioned in Section 14.4. Besides the original states it
has punctured ones, which hold only a leaf, its co-path and the output at the leaf (`Cut`). A root agrees off the path
with its punctured state. So a path-hiding encoding of the punctured form can be simulated from these data alone, by
encoding the punctured state (`Encoding.Hiding.simulated`). -/

open scoped Classical

noncomputable section

namespace Pke.Path

variable {St Out R E α : Type} {d : ℕ}

/-- One step of a shift register: drop the first entry and append `b`. -/
def shiftIn (v : Fin d → α) (b : α) : Fin d → α := fun i => if h : i + 1 < d then v ⟨i + 1, h⟩ else b

/-- The first entry of a register, or 0 if it is empty. -/
def first [Zero α] (v : Fin d → α) : α := if h : 0 < d then v ⟨0, h⟩ else 0

private theorem ofFn_shiftIn (v : Fin d → α) (b : α) : List.ofFn (shiftIn v b) = (List.ofFn v ++ [b]).tail := by
  cases d with
  | zero => rfl
  | succ d =>
    rw [List.ofFn_succ (f := v), List.ofFn_succ', List.concat_eq_append]
    simp [shiftIn, Fin.succ]

/-- The register contains the last `d` entries of the concatenation of its initial content and the word read. -/
private theorem ofFn_foldl_shiftIn (v : Fin d → α) (p : List α) :
    List.ofFn (p.foldl shiftIn v) = (List.ofFn v ++ p).drop p.length := by
  induction p generalizing v with
  | nil => simp
  | cons b p ih =>
    rw [List.foldl_cons, ih, ofFn_shiftIn, ← List.tail_append_of_ne_nil (by simp), List.drop_tail]
    simp

/-- After `i` shifts, entry `i` has come to the front. -/
private theorem first_foldl_shiftIn [Zero α] (v : Fin d → α) (b : α) (i : Fin d) :
    first ((List.replicate i b).foldl shiftIn v) = v i := by
  have head := congrArg (·[0]?) (ofFn_foldl_shiftIn v (List.replicate i b))
  rw [List.getElem?_drop, List.getElem?_append_left (by simp)] at head
  simpa [first, i.pos] using head

/-- Once `d` letters have been read, the register contains exactly the word read. -/
theorem foldl_shiftIn (v z : Fin d → α) : (List.ofFn z).foldl shiftIn v = z :=
  List.ofFn_injective (by simp [ofFn_foldl_shiftIn])

/-- A state of the punctured form. If its flag is set, it holds the rest of a path, the co-path and the output at the
leaf. Otherwise it holds a state of the original program. -/
abbrev Cut (St Out : Type) (d : ℕ) : Type := F2 × V d × (Fin d → St) × Out × St

variable [Zero St] [Zero Out]

/-- A state of the original program, viewed as a state of the punctured form. -/
def whole (a : St) : Cut St Out d := (0, 0, 0, 0, a)

/-- The punctured state with the leaf `z`, the co-path `L` and the output `o`. -/
def cut (z : V d) (L : Fin d → St) (o : Out) : Cut St Out d := (1, z, L, o, 0)

namespace Program
variable (P : Program St Out)

/-- The punctured form of `P`. A punctured state shifts its registers while the input follows its path, and becomes the
stored state of the sibling when the input branches off. -/
def punctured (d : ℕ) : Program (Cut St Out d) Out where
  next a b :=
    if a.1 = 0 then whole (P.next a.2.2.2.2 b)
    else if b = first a.2.1 then cut (shiftIn a.2.1 0) (shiftIn a.2.2.1 0) a.2.2.2.1 else whole (first a.2.2.1)
  out a := if a.1 = 0 then P.out a.2.2.2.2 else a.2.2.2.1

/-- The state of the original program at the node `p` below `a`. It is meaningful at the nodes that are not
punctured. -/
def inner (a : Cut St Out d) (p : List F2) : St := ((P.punctured d).node a p).2.2.2.2

/-- On the original states, the punctured form runs `P`. -/
theorem node_whole (a : St) (p : List F2) : (P.punctured d).node (whole a) p = whole (P.node a p) := by
  induction p generalizing a with
  | nil => rfl
  | cons b p ih => exact ih (P.next a b)

theorem inner_whole (a : St) (p : List F2) : P.inner (whole a : Cut St Out d) p = P.node a p := by
  rw [inner, node_whole, whole]

theorem value_whole {d' : ℕ} (a : St) (z : V d') : (P.punctured d).value (whole a) z = P.value a z := by
  rw [value, node_whole]
  rfl

/-- Following the path does nothing to the punctured state but shift it. -/
private theorem node_cut_take (z : V d) (L : Fin d → St) (o : Out) {k : ℕ} (hk : k ≤ d) :
    (P.punctured d).node (cut z L o) ((List.ofFn z).take k) =
      cut ((List.replicate k 0).foldl shiftIn z) ((List.replicate k 0).foldl shiftIn L) o := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.take_succ_eq_append_getElem (by simpa using hk), node_append, ih (by omega), List.getElem_ofFn,
      List.replicate_succ', List.replicate_succ', List.foldl_concat, List.foldl_concat]
    exact ite_eq_left (first_foldl_shiftIn z 0 ⟨k, hk⟩).symm

/-- After branching off at step `i`, the punctured form runs `P` from entry `i` of the stored co-path. -/
theorem node_cut_leave (z : V d) (L : Fin d → St) (o : Out) (i : Fin d) (p : List F2) :
    (P.punctured d).node (cut z L o) (leave z i ++ p) = whole (P.node (L i) p) := by
  have step : (P.punctured d).node (cut z L o) (leave z i) = whole (L i) := by
    rw [leave, node_append, node_cut_take _ _ _ _ i.2.le, ← first_foldl_shiftIn L 0 i]
    exact ite_eq_right (by simp [cut, first_foldl_shiftIn])
  rw [node_append, step, node_whole]

/-- At the end of its path, a punctured state gives the stored output. -/
theorem value_cut_self (z : V d) (L : Fin d → St) (o : Out) : (P.punctured d).value (cut z L o) z = o := by
  rw [value, ← List.take_of_length_le (l := List.ofFn z) List.length_ofFn.le, node_cut_take _ _ _ _ le_rfl]
  rfl

/-- Off the path, a state punctured with the co-path of `a` leads to the same states as `a`. -/
private theorem node_cut_leaving (a : St) (o : Out) {z : V d} {p : List F2} (h : Leaves p z) :
    (P.punctured d).node (cut z (P.leaving a z) o) p = whole (P.node a p) := by
  obtain ⟨i, q, rfl⟩ := h
  rw [node_cut_leave, node_append, leaving]

/-- At words that leave the path, the punctured state yields the same nodes as the root. -/
theorem inner_cut_leaving (a : St) (o : Out) {z : V d} {p : List F2} (h : Leaves p z) :
    P.inner (cut z (P.leaving a z) o) p = P.node a p := by
  rw [inner, node_cut_leaving _ _ _ h, whole]

/-- At words that leave the path, the node does not depend on the stored output. -/
theorem node_cut_congr (L : Fin d → St) (o o' : Out) {z : V d} {p : List F2} (h : Leaves p z) :
    (P.punctured d).node (cut z L o) p = (P.punctured d).node (cut z L o') p := by
  obtain ⟨i, q, rfl⟩ := h
  rw [node_cut_leave, node_cut_leave]

/-- In particular it gives the outputs of `a` at all other leaves. -/
theorem value_cut_leaving (a : St) (o : Out) {z z' : V d} (ne : z' ≠ z) :
    (P.punctured d).value (cut z (P.leaving a z) o) z' = P.value a z' := by
  rw [value, node_cut_leaving _ _ _ (leaves_ofFn ne)]
  rfl

/-- A root and its punctured state agree off the path. -/
theorem agreeOff_cut (a : St) (z : V d) :
    (P.punctured d).AgreeOff (whole a) (cut z (P.leaving a z) (P.value a z)) z := by
  refine ⟨by rw [value_whole, value_cut_self], funext fun i => ?_⟩
  rw [leaving, leaving, node_whole, node_cut_leaving _ _ _ (leaves_leave z i)]

end Program

/-- An encoding of the punctured program serves as its own simulator. -/
def Encoding.simulated (B : Encoding (Cut St Out d) Out R E d) : Simulated St Out R E d where
  enc a := B.enc (whole a)
  read := B.read
  sim z L o := B.enc (cut z L o)

variable [Finite R] [Nonempty R] {B : Encoding (Cut St Out d) Out R E d} {P : Program St Out}

/-- A correct encoding of the punctured form is a correct encoding of `P`. -/
theorem Encoding.Correct.simulated {δ : ℝ} (h : B.Correct (P.punctured d) δ) : B.simulated.Correct P δ :=
  fun a => by simpa only [Program.value_whole] using! h (whole a)

/-- **Path hiding gives simulation.** The encoding of a root is indistinguishable from that of its punctured state. -/
theorem Encoding.Hiding.simulated [Bits E] {s : ℕ} {ε : ℝ} (h : B.Hiding (P.punctured d) s ε) :
    B.simulated.Faithful P s ε :=
  fun a z => h _ _ z (P.agreeOff_cut a z)

end Pke.Path
