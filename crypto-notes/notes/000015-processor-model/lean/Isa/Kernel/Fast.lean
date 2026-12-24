import Isa.Kernel.Close
import Isa.Kernel.Meanings
/-! # The executor with closed alternatives -/
namespace Isa.Sym
open Core X86

set_option maxRecDepth 100000

noncomputable def Trie.getR.c {α : Type} (t : Trie α) : Nat → Option α :=
  Trie.rec (motive := fun _ => Nat → Option α) (fun _ => none)
    (fun v _ _ il ir k => @Bool.rec (fun _ => Option α)
      (@Bool.rec (fun _ => Nat → Option α) ir il (Nat.beq (Nat.land k 1) 0) (Nat.shiftRight k 1)) v (Nat.beq k 1)) t

theorem Trie.getR.c_eq : @Trie.getR.c = @Trie.getR := by
  rw [Trie.getR_eq]
  funext α t
  induction t with
  | nil => rfl
  | node v l r il ir =>
    funext k
    rw [Trie.getC, ← il, ← ir]
    change @Bool.rec (fun _ => Option α) (@Bool.rec (fun _ => Nat → Option α) (Trie.getR.c r) (Trie.getR.c l)
      (Nat.beq (Nat.land k 1) 0) (Nat.shiftRight k 1)) v (Nat.beq k 1) = _
    cases Nat.beq k 1 <;> cases Nat.beq (Nat.land k 1) 0 <;> rfl

noncomputable def Trie.setR.c {α : Type} (x : Option α) (t : Trie α) : Nat → Trie α :=
  Trie.rec (motive := fun _ => Nat → Trie α) (fun k => Trie.pathR x k k)
    (fun v l r il ir k => @Bool.rec (fun _ => Trie α)
      (@Bool.rec (fun _ => Trie α) (.node v l (ir (Nat.shiftRight k 1))) (.node v (il (Nat.shiftRight k 1)) r) (Nat.beq (Nat.land k 1) 0))
      (.node x l r) (Nat.beq k 1)) t

theorem Trie.setR.c_eq : @Trie.setR.c = @Trie.setR := by
  rw [Trie.setR_eq]
  funext α x t
  induction t with
  | nil => funext k; rw [Trie.setC, ← Trie.pathR_eq]; rfl
  | node v l r il ir =>
    funext k
    rw [Trie.setC, ← il, ← ir]
    change @Bool.rec (fun _ => Trie α) (@Bool.rec (fun _ => Trie α) (.node v l (Trie.setR.c x r (Nat.shiftRight k 1)))
      (.node v (Trie.setR.c x l (Nat.shiftRight k 1)) r) (Nat.beq (Nat.land k 1) 0)) (.node x l r) (Nat.beq k 1) = _
    cases Nat.beq k 1 <;> cases Nat.beq (Nat.land k 1) 0 <;> rfl

/-! The guard's functions that `kernelize` leaves as they are, since the kernel would unfold the large numeral of `biased` in comparing
them with their copies; here `biased` and `lineOf` are arguments. -/
def retF (biased : W → Nat) (G : Guard) (sp' : W) (rip : SV) (ok : Bool) : Option Guard :=
  match G.calls with
  | (slot, j) :: r => if slot + 8 = biased sp' ∧ rip = .code j then some { G with calls := r } else none
  | [] => if ok then some { G with done := true } else none

close_matches Guard.ret.k by retF biased

def guardAtF (lineOf : W → Nat) (S : St) (sp : W) (G : Guard) (x : Access) (b o : Nat) : Option Guard :=
  if Nat.ble G.top o then some G
  else if Nat.ble (lineOf sp) o && (!x.load || G.readable S.mem b o x.size) then
    some (if x.store.isEmpty then G else G.mark o x.size)
  else none

close_matches guardAt.k by guardAtF lineOf

def guardMoveF (biased lineOf : W → Nat) (i : Nat) (S S' : St) (b : Nat) (sp sp' : W) (G : Guard) (m : Mn) : Option Guard :=
  match
    (match m with
    | .s .call => some { G with calls := (biased sp', i + 1) :: G.calls }
    | .s .ret => G.ret sp' S'.rip (unwritten S.mem b sp.toNat)
    | .micro _ => none
    | _ => if G.keeps sp' then some G else none : Option Guard) with
  | some G => some (if lineOf sp < lineOf sp' then G.raise (lineOf sp') else G)
  | none => none

close_matches guardMove.k by guardMoveF biased lineOf

close_matches openCalls.k by openCallsF biased bias using openCallsF_eq
close_matches markPost.k by markPostF using markPostF_eq
close_matches stepUseAt.k by stepUseAtF using stepUseAtF_eq

close_matches runTM.k
close_matches finishN.k

theorem Reach.stepC {code ms data p j n m r r'} (hm : ms = code.meanings) (H : Reach code data p j n r)
    (e : runTM.k.c code ms p j m r H.ok = some r') : Reach code data p j (n + m) r' :=
  H.stepKM hm (runTM.k.c_eq ▸ e)

theorem Reach.checkC {code data p j r c fn} (hc : code = Trie.ofList p.code) (hd : data = SMem.init p.data)
    (H : Reach code data p j j.steps r) (e : finishN.k.c p j r H.ok = some (c, fn)) (w : wfBody fn.nIn fn.body = true) :
    Sym.check p j = some (c, fn) :=
  H.checkK hc hd (finishN.k.c_eq ▸ e) w

/-! The end of a long run in parts. -/

def finishOut (j : Job) (r : Raw) (h : r.Ok) : Option (List Atom × List (Nat × Stmt)) :=
  match outAtoms (r.st h) j.outs (r.st h).B with
  | none => none
  | some x => some (x.1, x.2.rev)

def finishRest (p : Program) (j : Job) (r : Raw) (h : r.Ok) : Option Contract :=
  let c : Contract := ⟨j.entry, j.regions, j.aligns, j.pre, numberOuts 0 j.outs ++
    restPost j.nArg (r.st h) (r.guard.hide (r.st h)) (placeTrie j.outs) (touched (r.st h)), toVal j.nArg (r.st h).rip, j.pub⟩
  if j.pub.all (· < j.nArg) && r.guard.final (r.st h) c && (small p c && c.wellFormed p) then some c else none

kernelize finishOut
kernelize finishRest
close_matches finishOut.k
close_matches finishRest.k

theorem Reach.checkLong {code data p j r c} {fn : Fn} {rev l t} (hc : code = Trie.ofList p.code) (hd : data = SMem.init p.data)
    (H : Reach code data p j j.steps r) (e : finishOut.k.c j r H.ok = some (fn.outs, rev)) (m : rev.map Prod.snd = l) (b : l.reverse = fn.body)
    (n : fn.nIn = j.nArg) (pub : pubBody (pubInputs j.nArg j.pub) j.nArg fn.body = t) (leaks : r.leaks.all (Atom.isPub t) = true)
    (k : finishRest.k.c p j r H.ok = some c) (w : wfBody fn.nIn fn.body = true) : Sym.check p j = some (c, fn) := by
  refine H.check hc hd (finishN_wf ?_ w)
  rw [finishOut.k.c_eq, finishOut.k_eq] at e; rw [finishRest.k.c_eq, finishRest.k_eq] at k
  unfold finishOut at e; unfold finishRest at k; unfold finishN
  generalize H.ok = h at e k ⊢
  have same : (r.st h).leaks = r.leaks := by cases r; rfl
  split at e
  · cases e
  · rename_i x eo
    obtain ⟨outs, B⟩ := x
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    have body : B.body = fn.body := by rw [← b, ← m, ← e.2]; rfl
    simp only [] at k
    split at k
    · rename_i q
      cases k
      simp only [Bool.and_eq_true] at q
      obtain ⟨i, s, o⟩ := fn
      simp only at e n body pub
      simp only [eo, pubNodes, body, pub, same, leaks, q.1.1, q.1.2, q.2.1, q.2.2, Bool.and_self, ite_true, e.1, n]
    · cases k

end Isa.Sym
