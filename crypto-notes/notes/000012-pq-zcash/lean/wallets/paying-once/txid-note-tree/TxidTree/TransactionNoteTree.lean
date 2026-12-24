import LedgerRules.StateSize
import LedgerRules.WireForms
/-! The transaction-id tree as the note tree: wtxids, members (trees of mined wtxids, or of mints) and a note's path. BlockLayout builds the page's layout on these definitions. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.TxidNoteTree
open Safe
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par)
def padSplit (l : List W) : List W := l ++ .replicate (4 - l.length) (zero o)
def quads (l : List W) : List (List W) := (chunks 4 ((l.length + 3) / 4) l).map (padSplit o)
def tc (t : Nat) (l : List W) : List (Call W) := (rootIn o t (2 * l.length - 1).log2 l).map (t, ·)
def side (l : List W) : W := tree o DomainTagNumber.wt ((quads o l).map (o.H DomainTagNumber.wc))
def sideCalls (l : List W) : List (Call W) := (quads o l).map (DomainTagNumber.wc, ·) ++ tc o DomainTagNumber.wt ((quads o l).map (o.H DomainTagNumber.wc))
def wIn (b : Body W) : List W := [(val o).n2 b.x b.fee, b.cmF, zero o, b.m o P, side o (b.pairs.map (·.1)), side o (b.pairs.map (·.2))]
def wid (b : Body W) : W := o.H DomainTagNumber.wtx (wIn o P b)
/-- a stamp's bodies, or a run of mints by the inputs of their cm -/
inductive Mem (W : Type) | stamp (bs : List (Body W)) | mints (cs : List (List W))
def Mem.ids : Mem W → List W | .stamp bs => bs.map (wid o P) | .mints cs => cs.map (o.H DomainTagNumber.cm)
def Mem.low : Mem W → List (Call W)
  | .stamp bs => bs.flatMap fun b => (DomainTagNumber.wtx, wIn o P b) :: (sideCalls o (b.pairs.map (·.1)) ++ sideCalls o (b.pairs.map (·.2))) | .mints cs => cs.map (DomainTagNumber.cm, ·)
/-- the leaves of a member -/
def Mem.leaves : Mem W → List W | .stamp bs => bs.flatMap Body.leaves | .mints cs => cs.map (o.H DomainTagNumber.cm)
/-- V's path; passed levels are dropped from p1, p2. kind 0 action, 1 change, 2 mint. -/
structure NP (W : Type) where
  kind : Nat
  q : List W
  (ef chg sd m t0 t1 : W)
  (p1 p2 p3 : Path W Bool)
def NP.wIn (n : NP W) (cm : W) : List W := [n.ef, if n.kind = 1 then cm else n.chg, n.sd, n.m, if n.kind = 1 then n.t0 else (val o).climb DomainTagNumber.wt (o.H DomainTagNumber.wc n.q) n.p1, n.t1]
def NP.w (n : NP W) (cm : W) : W := if n.kind = 2 then cm else o.H DomainTagNumber.wtx (n.wIn o cm)
variable {o P}
inductive Cl (o : Ops W) (D : List (Call W)) (t : Nat) (x : W) : W → Prop
  | here : Cl o D t x x
  | step {a b y} : (t, [a, b]) ∈ D → y = a ∨ y = b → Cl o D t x y → Cl o D t x (o.H t [a, b])
theorem climb_Cl {D t x} : ∀ {p : Path W Bool} {y}, Cl o D t x y → climbCalls o t y p ⊆ D → Cl o D t x ((val o).climb t y p)
  | [], _, h, _ => h
  | (b, s) :: p, y, h, c => by
    simp only [climbCalls, AppendTrees.calls, tag, List.map_cons, List.cons_subset] at c
    cases b
    · exact climb_Cl (p := p) (.step c.1 (.inl rfl) h) c.2
    · exact climb_Cl (p := p) (.step c.1 (.inr rfl) h) c.2
/-- x is an output under another tag -/
def Ty (o : Ops W) (D : List (Call W)) (t : Nat) (x : W) : Prop := ∃ s xs, (s, xs) ∈ D ∧ s ≠ t ∧ x = o.H s xs
theorem Cl.inv {D t x y} (h : Cl o D t x y) : y = x ∨ ∃ a b z, (t, [a, b]) ∈ D ∧ (z = a ∨ z = b) ∧ Cl o D t x z ∧ y = o.H t [a, b] := by
  cases h with
  | here => exact .inl rfl
  | step a b c => exact .inr ⟨_, _, _, a, b, c, rfl⟩
theorem typed {D t x} (nc : NC o.H (zero o) D) (tx : Ty o D t x) : ∀ {d xs}, (rootIn o t d xs).map (t, ·) ⊆ D → (∀ y ∈ xs, Ty o D t y) → Cl o D t x (root o t d xs) → x ∈ xs := by
  obtain ⟨s, zs, m, ne, rfl⟩ := tx
  have nil : ¬ Cl o D t (o.H s zs) (zero o) := fun h => by
    rcases h.inv with e | ⟨_, _, _, k, _, _, e⟩; exact nc.ne m e.symm; exact nc.ne k e.symm
  intro d; induction d with
  | zero => intro xs _ ty h; cases xs with
    | nil => exact (nil h).elim
    | cons y r =>
      rcases h.inv with e | ⟨_, _, _, k, _, _, e⟩; exact List.mem_cons.2 (.inl e.symm)
      obtain ⟨_, _, m', ne', e'⟩ := ty y (by simp); exact (ne' (nc.args m' k (e'.symm.trans e)).1).elim
  | succ d ih => intro xs c ty h; cases xs with
    | nil => exact (nil h).elim
    | cons y r =>
      simp only [rootIn, List.cons_append, List.map_cons, List.map_append, List.cons_subset, List.append_subset] at c
      rcases h.inv with e | ⟨_, _, _, k, z, h, e⟩; exact (ne (nc.args m c.1 e.symm).1).elim
      have := (nc.args c.1 k e).2; simp only [List.cons.injEq, and_true] at this
      rcases z with rfl | rfl
      · exact List.mem_of_mem_take (ih c.2.1 (fun y m => ty y (List.mem_of_mem_take m)) (this.1 ▸ h))
      · exact List.mem_of_mem_drop (ih c.2.2 (fun y m => ty y (List.mem_of_mem_drop m)) (this.2 ▸ h))
theorem chunks_mem {α} {x : α} {q} : ∀ {n l}, q ∈ chunks 4 n l → x ∈ q → x ∈ l
  | n+1, l, h, m => by
    rcases List.mem_cons.1 h with rfl | h; exact List.mem_of_mem_take m; exact List.mem_of_mem_drop (chunks_mem h m)
theorem side_ty {D} {l : List W} (c : sideCalls o l ⊆ D) : ∀ z ∈ (quads o l).map (o.H DomainTagNumber.wc), Ty o D DomainTagNumber.wt z := fun z m => by
  obtain ⟨q, m', rfl⟩ := List.mem_map.1 m; exact ⟨_, _, c (List.mem_append_left _ (List.mem_map_of_mem m')), by decide, rfl⟩
end LedgerRules.ChainCircuits.TxidNoteTree
