import Isa.LinkKernel
/-! # The check of a piece of a long program, without walking through all of its text and labels -/
namespace Isa.Link
open Core
set_option maxRecDepth 100000

/-- All lists but the last have m members, and the last has no more. -/
def even {α : Type} (m : Nat) : List (List α) → Bool
  | [] => true
  | [l] => l.length ≤ m
  | l :: r => l.length == m && even m r

theorem even_drop {α : Type} {m : Nat} : ∀ {L : List (List α)} j, even m L = true → L.flatten.drop (m * j) = (L.drop j).flatten
  | _, 0, _ => rfl
  | [], _ + 1, _ => by simp
  | [l], j + 1, h => by simpa [even] using Nat.le_trans (of_decide_eq_true h) (Nat.le_mul_of_pos_right m (Nat.succ_pos j))
  | l :: l' :: r, j + 1, h => by
    simp only [even, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.flatten_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, ← h.1, List.drop_left, h.1, even_drop j h.2]; rfl

def labelAt (m : Nat) (L : List (List Nat)) (k : Nat) : Nat := ((L.drop (k / m)).flatten).getD (k % m) 0
theorem labelAt_eq {m L} (h : even m L = true) (k) : L.flatten.getD k 0 = labelAt m L k := by
  rw [labelAt, ← even_drop _ h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.div_add_mod]

/-! `one`, `row` and `rows`, with the distances of the symbols given -/

def oneBy (f : Sym → W) (I : Image) (o : Observer) (x : Instr) (a b : Nat) (ws : List Byte) : Option (List Owed) :=
  match decode I.a64 ws with
  | none => none
  | some (y, n) =>
    if !names x (fun _ => true) && a + n == b && is y (strip x) then
      if (sem (x.seenBy o)).all fun μ => (target μ :: exprs μ).all noSym then some [] else none
    else do
      let μ ← sem (x.seenBy o)
      let ν ← sem (y.seenBy o)
      let l ← sameAll (← normAll (fun s => some (f s)) (.ofNat 64 b) (exprs μ)) (← normAll (fun _ => none) (.ofNat 64 (a + n)) (exprs ν))
      if is (mapE (fun _ => .next) μ) (mapE (fun _ => .next) ν) && (!idle μ || is x.mn y.mn) && a + n ≤ b &&
          ((μ.next matches .jump _) || pads I.a64 (b - a) n ws) && aim I b (a + n == b || !(μ.next matches .branch ..))
            (← norm (fun s => some (f s)) (.ofNat 64 b) (target μ)) (← norm (fun _ => none) (.ofNat 64 (a + n)) (target ν)) then
        if names x (· matches .data _) then some (l.map fun z => .eq z.1 z.2) else if l.all fun z => z.1 == z.2 then some [] else none
      else none

def rowBy (f : Sym → W) (I : Image) (o : Observer) (x : Instr) (a b : Nat) (ws : List Byte) : Option (List Owed) :=
  if a < b && b < 2 ^ 64 && (!I.a64 || a % 4 == 0) && !(x.forPublic && x.plainLoad && o.contains .reload) then
    match x.mn, x.ops with
    | .s .ud, _ | .a .udf, _ => some []
    | .a (.adr d), [.mem { sym := some s, disp, .. }] =>
      if I.a64 && a + 8 ≤ b then (if d < 31 && is (strip x) (adr d s disp) && pads true (b - a) 8 ws then some [.pair a d (f s + disp)] else none) else oneBy f I o x a b ws
    | _, _ => oneBy f I o x a b ws
  else none

def rowsBy (f : Sym → W) (I : Image) (o : Observer) : List Instr → List Nat → List Byte → Option (List Owed)
  | [], _, _ => some []
  | x :: xs, a :: b :: ps, ws => (rowBy f I o x a b ws).bind fun l => (rowsBy f I o xs (b :: ps) (ws.drop (b - a))).map (l ++ ·)
  | _, _, _ => none

theorem rowsBy_off {I o} : ∀ xs ps ws, rowsBy (off I) I o xs ps ws = rows I o xs ps ws
  | [], _, _ | _ :: _, [], _ | _ :: _, [_], _ => rfl
  | _ :: xs, _ :: b :: ps, _ => by simp only [rowsBy, rows, rowsBy_off xs]; rfl

/-- The text in lists of t instructions, and the labels in lists of r t -/
structure Cut where
  text : List (List Instr)
  labels : List (List Nat)
  (t r : Nat)

def Cut.Fits (C : Cut) (p : Program) (O : Object) : Prop := p.code = C.text.flatten ∧ O.labels = C.labels.flatten ∧ (even C.t C.text && even (C.t * C.r) C.labels) = true
def Cut.code (C : Cut) (j : Nat) : List Instr := (C.text.drop (C.r * j)).flatten.take (C.t * C.r)
def Cut.places (C : Cut) (j : Nat) : List Nat := (C.labels.drop j).flatten
def Cut.bytes (C : Cut) (O : Object) (c : Choice) (j : Nat) : List Byte := (O.from c j).drop (if j = 0 then (C.places 0).getD 0 0 else 0)
def Cut.off (C : Cut) (I : Image) : Sym → W
  | .code k => BitVec.ofNat 64 (labelAt (C.t * C.r) C.labels k)
  | .data j => (I.data.getD j default).1

def Cut.piece (C : Cut) (O : Object) (o : Observer) (n : Nat) (c : Choice) (j : Nat) : Option (List Owed) :=
  let skip := if j = 0 then (C.places 0).getD 0 0 else 0
  if j + 1 == n || O.pieces[j]?.any fun z => skip ≤ (fill (c.2 j) 0 z.2 z.1).length &&
      (C.places j).getD 0 0 + ((fill (c.2 j) 0 z.2 z.1).length - skip) == (C.places (j + 1)).getD 0 0 then
    rowsBy (C.off (O.link c)) (O.link c) o (C.code j) (C.places j) (C.bytes O c j)
  else none
def Cut.pieceOk (C : Cut) (O : Object) (o : Observer) (n : Nat) (c : Choice) (j : Nat) : Bool := (C.piece O o n c j).any (·.all (·.ok (O.link c)))

variable {C : Cut} {p : Program} {O : Object} (h : C.Fits p O)
include h
theorem Cut.Fits.code (j) : C.code j = (p.code.drop (C.t * C.r * j)).take (C.t * C.r) := by
  rw [Cut.code, h.1, Nat.mul_assoc, even_drop _ (Bool.and_eq_true_iff.1 h.2.2).1]
theorem Cut.Fits.places (j) : C.places j = O.labels.drop (C.t * C.r * j) := by rw [Cut.places, h.2.1, even_drop _ (Bool.and_eq_true_iff.1 h.2.2).2]
theorem Cut.Fits.bytes (c j) : C.bytes O c j = (O.from c j).drop (if j = 0 then O.labels.getD 0 0 else 0) := by rw [Cut.bytes, h.places]; rfl
theorem Cut.Fits.piece (o n c j) : C.piece O o n c j = Link.piece p O o (C.t * C.r) n c j := by
  have : C.off (O.link c) = Link.off (O.link c) := funext fun s => by
    cases s
    · simp only [Cut.off, Link.off, Object.link, h.2.1, labelAt_eq (Bool.and_eq_true_iff.1 h.2.2).2]
    · rfl
  simp only [Cut.piece, Link.piece, this, rowsBy_off, h.code, h.bytes, h.places, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero, Nat.mul_zero]
theorem Cut.Fits.pieceOk (o n c j) : C.pieceOk O o n c j = Link.pieceOk p O o (C.t * C.r) n c j := by rw [Cut.pieceOk, h.piece]; rfl
omit h

run_cmd Kernelize.scope.set `Isa.Link
rewire oneBy
rewire rowBy
rewire rowsBy._f
rewire rowsBy
rewire Cut.bytes
rewire Cut.piece
rewire Cut.pieceOk

end Isa.Link
