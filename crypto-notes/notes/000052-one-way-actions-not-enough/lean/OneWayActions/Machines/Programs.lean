import OneWayActions.Definitions.Oracles
import OneWayActions.Machines.BitLists

/-!
# Straight-line programs with an oracle

A program is what one party of a protocol does between two messages. Each instruction adds a wire, and wires are counted back
from the newest. So a program works on whatever is on top of the list of wires, and programs are composed by concatenation.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography

/-- A function of two wires, or a query to the oracle. -/
abbrev Instruction : Type := ((Bool → Bool → Bool) × ℕ × ℕ) ⊕ List ℕ

/-- The new wire that an instruction computes from the wires `w`. -/
def Instruction.value (O : Oracle) (w : List Bool) : Instruction → Bool
  | .inl (f, i, j) => f (w.getD i false) (w.getD j false)
  | .inr wires => O (wires.map (w.getD · false))

/-- The same instruction, to be run after `d` more wires have been added. -/
def Instruction.delay (d : ℕ) (i : Instruction) : Instruction :=
  i.elim (fun g => .inl (g.1, d + g.2.1, d + g.2.2)) fun wires => .inr (wires.map (d + ·))

theorem Instruction.value_delay (O : Oracle) (v w : List Bool) (i : Instruction) :
    (i.delay v.length).value O (v ++ w) = i.value O w := by
  cases i <;> simp [delay, value, List.getElem?_append_right, Function.comp_def]

/-- A list of instructions. -/
abbrev StraightLine : Type := List Instruction

namespace StraightLine
variable {O : Oracle}

/-- The wires after the program. -/
def run (P : StraightLine) (O : Oracle) (w : List Bool) : List Bool := P.foldl (fun w i => Instruction.value O w i :: w) w

theorem run_append (P Q : StraightLine) (w : List Bool) : (P ++ Q).run O w = Q.run O (P.run O w) := List.foldl_append

/-- If `x` is on top of the wires before the program, then `y` is on top after it. -/
def Turns (P : StraightLine) (O : Oracle) (x y : List Bool) : Prop := ∀ w, x <+: w → y <+: P.run O w

theorem Turns.append {P Q : StraightLine} {x y z : List Bool} (hP : P.Turns O x y) (hQ : Q.Turns O y z) :
    (P ++ Q).Turns O x z :=
  fun w top => run_append P Q w ▸ hQ _ (hP w top)

/-- A loop, unrolled. -/
theorem turns_flatMap {P : ℕ → StraightLine} (x : ℕ → List Bool) (h : ∀ i, (P i).Turns O (x i) (x (i + 1))) (n : ℕ) :
    Turns ((List.range n).flatMap P) O (x 0) (x n) := by
  induction n with
  | zero => exact fun _ top => top
  | succ n ih => simpa [List.range_succ] using ih.append (h n)

/-- Instructions that all refer to the same wires, run one after another. -/
def layer (l : List Instruction) : StraightLine := l.reverse.mapIdx fun d i => Instruction.delay d i

theorem run_layer (l : List Instruction) (w : List Bool) : (layer l).run O w = l.map (Instruction.value O w) ++ w := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have split : layer (i :: l) = layer l ++ [i.delay (l.map (Instruction.value O w)).length] := by simp [layer]
    rw [split, run_append, ih]
    exact congrArg (· :: _) (i.value_delay O _ w)

/-! ## A circuit as a program

An instruction has no constant wires, so the constants that a gate reads are built into its function. -/

variable {k m s : ℕ}

/-- The wire on which an input or a gate is found, after `g` gates have been run. -/
def place (g : ℕ) (v : Fin k ⊕ F2 ⊕ Fin s) : ℕ :=
  v.elim (fun i => g + i.val) fun v => v.elim (fun _ => 0) fun gate => g - 1 - gate.val

/-- The value of an input, a constant or a gate, given the bit `b` on that wire. -/
def meaning (g : ℕ) (v : Fin k ⊕ F2 ⊕ Fin s) (b : Bool) : F2 :=
  v.elim (fun _ => F2.ofBool b) fun v => v.elim (fun c => c) fun gate => if gate.val < g then F2.ofBool b else 0

/-- The instruction that applies `op` to `u` and `v`, after `g` gates have been run. -/
def ofGate (g : ℕ) (op : F2 → F2 → F2) (u v : Fin k ⊕ F2 ⊕ Fin s) : Instruction :=
  .inl (fun a b => F2.toBool (op (meaning g u a) (meaning g v b)), place g u, place g v)

/-- Run the gates in order, and copy the outputs to the top. -/
def ofGates (C : Gates (Fin k) (Fin m) s) : StraightLine :=
  List.ofFn (fun g => ofGate g.val (C.op g) (C.left g) (C.right g)) ++
    layer (List.ofFn fun j => ofGate s (fun a _ => a) (C.out j) (C.out j))

/-- The input `x` and the values of the first `g` gates are in their places among the wires `w`. -/
def InPlace (C : Gates (Fin k) (Fin m) s) (x : Str k) (g : ℕ) (w : List Bool) : Prop :=
  ∀ v, meaning g v (w.getD (place g v) false) = v.elim x (Sum.elim id fun gate => if gate.val < g then C.value x gate else 0)

/-- The next instruction puts one more gate in place. -/
theorem InPlace.succ {C : Gates (Fin k) (Fin m) s} {x : Str k} {g : Fin s} {w : List Bool} (h : InPlace C x g w) :
    InPlace C x (g + 1) ((ofGate g (C.op g) (C.left g) (C.right g)).value O w :: w) := by
  have new : (ofGate g (C.op g) (C.left g) (C.right g)).value O w = F2.toBool (C.value x g) := by
    rw [ofGate, Instruction.value, h, h, Gates.value]
    rfl
  rw [new]
  rintro (i | c | gate)
  · simpa [meaning, place, Nat.add_right_comm _ 1] using h (.inl i)
  · rfl
  · obtain earlier | same | later := lt_trichotomy gate.val g.val
    · have shift : g.val - gate.val = g.val - 1 - gate.val + 1 := by omega
      have old := h (.inr (.inr gate))
      simp only [meaning, place, Sum.elim_inr, ite_eq_left earlier, ite_eq_left (Nat.lt_succ_of_lt earlier)] at old ⊢
      rwa [Nat.add_sub_cancel, shift]
    · simp [meaning, place, Fin.ext same]
    · simp only [meaning, Sum.elim_inr, ite_eq_right (show ¬gate.val < g.val + 1 by omega)]

/-- So after `g` instructions, the first `g` gates are in place. -/
theorem inPlace_run (C : Gates (Fin k) (Fin m) s) (x : Str k) (rest : List Bool) {g : ℕ} (le : g ≤ s) :
    InPlace C x g <|
      run ((List.ofFn fun g => ofGate g.val (C.op g) (C.left g) (C.right g)).take g) O (listOfStr x ++ rest) := by
  induction g with
  | zero =>
    rintro (i | c | gate)
    · exact Eq.trans (by simp [meaning, place, run, strOfList]) (congrFun (strOfList_listOfStr_append x rest) i)
    · rfl
    · rfl
  | succ g ih =>
    rw [List.take_add_one, run_append, List.getElem?_ofFn, dite_eq_left (show g < s from le)]
    exact InPlace.succ (g := ⟨g, le⟩) (ih (by omega))

/-- The program computes what the circuit does. -/
theorem turns_ofGates (C : Gates (Fin k) (Fin m) s) (x : Str k) :
    (ofGates C).Turns O (listOfStr x) (listOfStr (C.run x)) := by
  rintro _ ⟨rest, rfl⟩
  have atEnd := inPlace_run (O := O) C x rest le_rfl
  rw [List.take_of_length_le List.length_ofFn.le] at atEnd
  rw [ofGates, run_append, run_layer, List.map_ofFn]
  refine ⟨_, congrArg (List.ofFn · ++ _) (funext fun j => congrArg F2.toBool (Eq.trans ?_ (atEnd (C.out j)).symm))⟩
  simp [Gates.run]

/-! ## Writing these programs down -/

variable {α : Type} {e : α → Tree}

@[ptime] theorem ptime_layer {l : α → List Instruction} (hl : PTime e l) : PTime e fun a => layer (l a) := by
  unfold layer Instruction.delay
  ptime

theorem ptime_ofGate {k s g : α → ℕ} {op : α → F2 → F2 → F2} {u v : ∀ a, Fin (k a) ⊕ F2 ⊕ Fin (s a)} (hg : PTime e g)
    (hop : PTime e op) (hu : PTime e u) (hv : PTime e v) : PTime e fun a => ofGate (g a) (op a) (u a) (v a) := by
  unfold ofGate meaning place
  ptime

theorem ptime_ofGates {k m s : α → ℕ} {C : ∀ a, Gates (Fin (k a)) (Fin (m a)) (s a)} (hm : PTime e m) (hs : PTime e s)
    (hC : PTime e C) : PTime e fun a => ofGates (C a) := by
  unfold ofGates
  ptime [ptime_ofGate]

end StraightLine
end OneWayActions
