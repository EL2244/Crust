import Isa.Sym.Exec
/-!
# A run of the symbolic executor in pieces

The kernel keeps what it has evaluated until a proof ends, so long runs are cut into several proofs,
with the states between them written out.
-/
namespace Isa.Sym
open Core X86

/-- A state without its proof. -/
structure Raw where
  regs : Trie SV
  mem : SMem
  rip : SV
  base : Nat
  next : Nat
  rev : List (Nat × Stmt)
  memo : Trie (List (Nat × Stmt))
  flags : Trie Stmt
  want : Option (List Nat)
  hits : List Nat
  leaks : List Atom
  path : List Bool
  guard : Guard

def St.raw : St → Guard → Raw
  | ⟨regs, mem, rip, ⟨base, next, rev, memo, flags, want, hits, _⟩, leaks, path⟩, G =>
    ⟨regs, mem, rip, base, next, rev, memo, flags, want, hits, leaks, path, G⟩

def Raw.Ok (r : Raw) : Prop := Inv r.base r.next r.rev r.memo r.flags

def Raw.st : (r : Raw) → r.Ok → St
  | ⟨regs, mem, rip, base, next, rev, memo, flags, want, hits, leaks, path, _⟩, h =>
    ⟨regs, mem, rip, ⟨base, next, rev, memo, flags, want, hits, h⟩, leaks, path⟩

def startS (data : SMem) (p : Program) (j : Job) : Option St :=
  if j.regions.all (fun r => Nat.ble p.data.length r.base) then
    match initPre j.nArg j.pre Trie.empty data with
    | none => none
    | some (regs, m) => some ⟨regs, m, .code j.entry, Bld.init j.nArg j.want, [], j.path⟩
  else none

def startT (data : SMem) (p : Program) (j : Job) : Option Raw :=
  match startS data p j with
  | some S => some (S.raw (.init j S))
  | none => none

def runT (code : Trie Instr) (p : Program) (j : Job) (n : Nat) (r : Raw) (h : r.Ok) : Option Raw :=
  match runG { j.cfg p with code } n (r.st h) r.guard with
  | some x => some (x.1.raw x.2)
  | none => none

def finishT (p : Program) (j : Job) (r : Raw) (h : r.Ok) : Option (Contract × Fn) :=
  match j.finishG (r.st h, r.guard) with
  | some x => if small p x.1 && x.1.wellFormed p then some x else none
  | none => none

/-- `finishT` without the test that the body is well formed. -/
def finishN (p : Program) (j : Job) (r : Raw) (h : r.Ok) : Option (Contract × Fn) :=
  match outAtoms (r.st h) j.outs (r.st h).B with
  | none => none
  | some (outs, B) =>
    let c : Contract := ⟨j.entry, j.regions, j.aligns, j.pre, numberOuts 0 j.outs ++
      restPost j.nArg (r.st h) (r.guard.hide (r.st h)) (placeTrie j.outs) (touched (r.st h)), toVal j.nArg (r.st h).rip, j.pub⟩
    if j.pub.all (· < j.nArg) && (r.st h).leaks.all (Atom.isPub (pubNodes j.nArg j.pub B.body)) &&
        r.guard.final (r.st h) c && (small p c && c.wellFormed p) then some (c, ⟨j.nArg, B.body, outs⟩) else none

theorem finishN_wf {p j r h c fn} (e : finishN p j r h = some (c, fn)) (w : wfBody fn.nIn fn.body = true) :
    finishT p j r h = some (c, fn) := by
  unfold finishN at e
  unfold finishT Job.finishG Job.finish
  split at e
  · cases e
  · rename_i outs B eo
    simp only [] at e
    split at e
    · rename_i k
      cases e
      simp only [Bool.and_eq_true] at k
      simp only [eo, show wfBody j.nArg B.body = true from w, k.1.1.1, k.1.1.2, k.1.2, k.2.1, k.2.2, Bool.and_self, ite_true]
    · cases e

/-- Tests the first `n` statements. -/
def wfTake : Nat → Nat → List Stmt → Option (Nat × List Stmt)
  | 0, i, l => some (i, l)
  | _ + 1, i, [] => some (i, [])
  | n + 1, i, s :: l => if s.atoms.all (·.lt i) then wfTake n (i + s.width) l else none

theorem wfTake_sound : ∀ {n i l j r}, wfTake n i l = some (j, r) → wfBody j r = true → wfBody i l = true
  | 0, _, _, _, _, e, w => by cases e; exact w
  | _ + 1, _, [], _, _, _, _ => rfl
  | n + 1, i, s :: l, j, r, e, w => by
    simp only [wfTake] at e
    split at e
    · rename_i k; simp only [wfBody, k, wfTake_sound e w, Bool.and_self]
    · cases e

/-- After `n` steps the state is `r`. -/
def Reach (code : Trie Instr) (data : SMem) (p : Program) (j : Job) (n : Nat) (r : Raw) : Prop :=
  ∃ h, ((startS data p j).bind fun S => runG { j.cfg p with code } n S (.init j S)) = some (r.st h, r.guard)

theorem St.raw_st (S : St) (G : Guard) : ∃ h, (S, G) = ((S.raw G).st h, (S.raw G).guard) := ⟨S.B.inv, rfl⟩

theorem runG_add (g : Cfg) : ∀ (n m : Nat) (S : St) (G : Guard),
    runG g (n + m) S G = (runG g n S G).bind fun x => runG g m x.1 x.2
  | 0, m, S, G => by simp [runG]
  | n + 1, m, S, G => by
    rw [Nat.add_right_comm]
    simp only [runG]
    split
    · rfl
    · exact runG_add g n m _ _

theorem Reach.ok {code data p j n r} (h : Reach code data p j n r) : r.Ok := h.1

theorem Reach.start {code data p j r} (e : startT data p j = some r) : Reach code data p j 0 r := by
  unfold startT at e
  split at e
  · rename_i S k
    cases e
    obtain ⟨h, hS⟩ := S.raw_st (.init j S)
    exact ⟨h, by rw [k, ← hS]; rfl⟩
  · cases e

theorem Reach.step {code data p j n m r r'} (H : Reach code data p j n r)
    (e : runT code p j m r H.ok = some r') : Reach code data p j (n + m) r' := by
  obtain ⟨h, H⟩ := H
  replace e : runT code p j m r h = some r' := e
  unfold runT at e
  split at e
  · rename_i S k
    cases e
    obtain ⟨h', hS⟩ := S.1.raw_st S.2
    refine ⟨h', ?_⟩
    rw [← hS, show (S.1, S.2) = S from rfl, ← k]
    cases e0 : startS data p j with
    | none => rw [e0] at H; cases H
    | some S0 =>
      rw [e0] at H
      simp only [Option.bind_some] at H ⊢
      rw [runG_add, H]; rfl
  · cases e

theorem Reach.check {code data p j r x} (hc : code = Trie.ofList p.code) (hd : data = SMem.init p.data)
    (H : Reach code data p j j.steps r) (e : finishT p j r H.ok = some x) : Sym.check p j = some x := by
  subst hc hd
  obtain ⟨h, H⟩ := H
  replace e : finishT p j r h = some x := e
  unfold startS at H
  unfold Sym.check check0 Job.init
  split at H
  · rename_i k
    rw [ite_eq_left k]
    split at H
    · cases H
    · rename_i regs m ei
      simp only [Option.bind_some] at H
      have H' : runG (j.cfg p) j.steps ⟨regs, m, .code j.entry, Bld.init j.nArg j.want, [], j.path⟩
          (.init j ⟨regs, m, .code j.entry, Bld.init j.nArg j.want, [], j.path⟩) = some (r.st h, r.guard) := H
      simp only [ei, H']
      exact e
  · cases H

end Isa.Sym
