import Isa.IR
/-!
# Word programs packed into numbers

Compiling a long literal is slow.  A literal is therefore left uncompiled and proved equal, by evaluation in the
kernel, to the unpacking of a number, which stands for it in compiled code.
-/
namespace Isa.Word
open Isa

/-- `k x`, with `x` evaluated first. -/
@[inline] def strict {α : Type} (x : Nat) (k : Nat → α) : α :=
  Nat.casesOn x (k 0) fun n => k (Nat.succ n)

/-- Field `j` of 66 bits. -/
def field (N j : Nat) : Nat := Nat.land (Nat.shiftRight N (Nat.mul 66 j)) 0x3ffffffffffffffff

def unpackAtom (t : Nat) : Atom :=
  strict t fun t => Nat.casesOn (Nat.land t 1) (.c (BitVec.ofNat 64 (Nat.shiftRight t 1))) fun _ => .n (Nat.shiftRight t 1)

def unpackAtoms (N : Nat) : Nat → Nat → List Atom
  | 0, _ => []
  | k + 1, j => strict j fun j => unpackAtom (field N j) :: unpackAtoms N k (Nat.succ j)

noncomputable def unpackAtomsR (N k : Nat) : Nat → List Atom :=
  Nat.rec (fun _ => []) (fun _ ih j => strict j fun j => unpackAtom (field N j) :: ih (Nat.succ j)) k

@[csimp] theorem unpackAtomsR_eq : @unpackAtomsR = @unpackAtoms := by
  funext N k
  induction k with
  | zero => rfl
  | succ k ih => funext j; rw [unpackAtoms, ← ih]; rfl

def unpackSlices (N : Nat) : Nat → Nat → List Slice
  | 0, _ => []
  | k + 1, j => strict j fun j => strict (field N (Nat.succ j)) fun t =>
      ⟨unpackAtom (field N j), Nat.land t 0xffffffff, Nat.shiftRight t 32⟩ :: unpackSlices N k (Nat.add j 2)

@[inline] def unpackStmt (ops : List Op) (N j : Nat) (rest : Nat → List Stmt) : List Stmt :=
  strict j fun j => strict (field N j) fun t => strict (Nat.shiftRight t 3) fun r =>
    Nat.casesOn (Nat.land t 7)
      (.op (ops.getD r .add) (unpackAtom (field N (Nat.add j 1))) (unpackAtom (field N (Nat.add j 2)))
        (unpackAtom (field N (Nat.add j 3))) :: rest (Nat.add j 4)) fun c => Nat.casesOn c
      (.cat (unpackSlices N r (Nat.succ j)) :: rest (Nat.add (Nat.succ j) (Nat.mul 2 r))) fun c => Nat.casesOn c
      (.sel (unpackAtom (field N (Nat.succ j))) (unpackAtomsR N r (Nat.add j 2)) :: rest (Nat.add (Nat.add j 2) r))
      fun c => Nat.casesOn c
      (.app (field N (Nat.succ j)) (unpackAtomsR N r (Nat.add j 3)) (field N (Nat.add j 2)) ::
        rest (Nat.add (Nat.add j 3) r)) fun _ =>
      .assert (unpackAtom (field N (Nat.succ j))) :: rest (Nat.add j 2)

def unpackStmts (ops : List Op) (N : Nat) (tail : List Stmt) : Nat → Nat → List Stmt
  | 0, _ => tail
  | k + 1, j => unpackStmt ops N j fun j => unpackStmts ops N tail k j

noncomputable def unpackStmtsR (ops : List Op) (N : Nat) (tail : List Stmt) (k : Nat) : Nat → List Stmt :=
  Nat.rec (fun _ => tail) (fun _ ih j => unpackStmt ops N j ih) k

@[csimp] theorem unpackStmtsR_eq : @unpackStmtsR = @unpackStmts := by
  funext ops N tail k
  induction k with
  | zero => rfl
  | succ k ih => funext j; rw [unpackStmts, ← ih]; rfl

def packAtom : Atom → Nat
  | .c v => 2 * v.toNat
  | .n i => 2 * i + 1

def packStmt (ops : List Op) : Stmt → List Nat
  | .op o a b c => [8 * ops.idxOf o, packAtom a, packAtom b, packAtom c]
  | .cat l => (8 * l.length + 1) :: l.flatMap fun s => [packAtom s.src, s.lo + 2 ^ 32 * s.len]
  | .sel x alts => (8 * alts.length + 2) :: packAtom x :: alts.map packAtom
  | .app f args k => (8 * args.length + 3) :: f :: k :: args.map packAtom
  | .assert a => [4, packAtom a]

def packFields (l : List Nat) : Nat := l.foldr (fun t r => t + r <<< 66) 0

end Isa.Word
