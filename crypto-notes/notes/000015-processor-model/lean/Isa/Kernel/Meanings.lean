import Isa.Sym.KernelCheck
import Isa.Kernel.Calls
/-!
# The executor with the meanings of the instructions computed once

`stepP` computes `sem ins` at every step, which is about half of a step in the kernel.  Here the meanings of all
instructions of a program are a table, computed once for the program (`Trie.meanings`), and the run reads them there.
The runs are the same (`runTM_eq`).
-/
namespace Isa.Sym
open Core X86

set_option maxRecDepth 100000

/-- The name and the meaning of an instruction. -/
def meaning (x : Instr) : Option (Mn × Micro) := (sem x).map fun μ => (x.mn, μ)

/-- The meaning of each instruction of a table. -/
def Trie.meanings : Trie Instr → Trie (Mn × Micro)
  | .nil => .nil
  | .node v l r => .node (v.bind meaning) l.meanings r.meanings

theorem Trie.getC_meanings : ∀ (t : Trie Instr) (k : Nat), t.meanings.getC k = (t.getC k).bind meaning
  | .nil, _ => rfl
  | .node v l r, k => by
    simp only [Trie.meanings, Trie.getC]
    cases Nat.beq k 1 <;> cases Nat.beq (Nat.land k 1) 0 <;> simp [Trie.getC_meanings]

theorem Trie.get_meanings (t : Trie Instr) (k : Nat) : t.meanings.get k = (t.get k).bind meaning := by
  simp only [Trie.get, Trie.getR_eq]; exact Trie.getC_meanings t _

/-- `stepP` that reads the meaning of instruction `i` in `ms`. -/
def stepPM (g : Cfg) (ms : Trie (Mn × Micro)) (S : St) (G : Guard) : Option (St × Guard) :=
  match S.rip with
  | .code i =>
    match (g.uses.get i).bind (pickAt g S) with
    | some (u, μ) => u.open fun u =>
      if u.c.entry = i then
        match stepUseAt g u μ S with
        | none => none
        | some S' => guardWith S S' G fun b sp sp' => guardUse g S S' b sp sp' G u μ
      else none
    | none =>
      match ms.get i with
      | none => none
      | some (mn, μ) =>
        match stepMicro g i μ S with
        | none => none
        | some S' => guardWith S S' G fun b sp sp' => guardInstr g i S S' b sp sp' G mn μ
  | _ => none

theorem stepPM_eq {g : Cfg} {ms} (h : ms = g.code.meanings) (S : St) (G : Guard) : stepPM g ms S G = stepP g S G := by
  subst h
  unfold stepPM stepP
  cases hr : S.rip <;> simp only []
  rename_i i
  cases hu : (g.uses.get i).bind (pickAt g S) with
  | some x => rfl
  | none =>
    simp only []
    rw [Trie.get_meanings]
    cases g.code.get i with
    | none => rfl
    | some ins =>
      simp only [Option.bind_some, meaning]
      cases sem ins <;> rfl

def stepGM (g : Cfg) (ms : Trie (Mn × Micro)) (S : St) (G : Guard) : Option (St × Guard) :=
  match stepPM g ms S G with
  | some x => some x
  | none => stepPM g ms (G.prepare g S) G

def runGM (g : Cfg) (ms : Trie (Mn × Micro)) : Nat → St → Guard → Option (St × Guard)
  | 0, S, G => some (S, G)
  | n + 1, S, G =>
    match stepGM g ms S G with
    | none => none
    | some x => runGM g ms n x.1 x.2

theorem runGM_eq {g : Cfg} {ms} (h : ms = g.code.meanings) : ∀ n S G, runGM g ms n S G = runG g n S G
  | 0, _, _ => rfl
  | n + 1, S, G => by
    have e : stepGM g ms S G = stepG g S G := by simp only [stepGM, stepG, stepPM_eq h]; rfl
    simp only [runGM, runG, e]
    cases stepG g S G with
    | none => rfl
    | some x => exact runGM_eq h n x.1 x.2

def runTM (code : Trie Instr) (ms : Trie (Mn × Micro)) (p : Program) (j : Job) (n : Nat) (r : Raw) (h : r.Ok) : Option Raw :=
  match runGM { j.cfg p with code } ms n (r.st h) r.guard with
  | some x => some (x.1.raw x.2)
  | none => none

theorem runTM_eq {code ms} (hm : ms = code.meanings) (p : Program) (j : Job) (n : Nat) (r : Raw) (h : r.Ok) :
    runTM code ms p j n r h = runT code p j n r h := by
  simp only [runTM, runT, runGM_eq (g := { j.cfg p with code }) hm]
  rfl

kernelize runTM

theorem Reach.stepKM {code ms data p j n m r r'} (hm : ms = code.meanings) (H : Reach code data p j n r)
    (e : runTM.k code ms p j m r H.ok = some r') : Reach code data p j (n + m) r' :=
  H.step (by rw [← runTM_eq hm]; exact runTM.k_eq ▸ e)

end Isa.Sym
