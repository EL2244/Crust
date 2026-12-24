import PrunedLedger.PlanOrderRing
/-! Definitions for the leak table. Leak off Bad is read through Fix. -/
namespace PrunedLedger
open Hide
variable (P : Params) {U : Nat} (E : Env U T)
/-- what has happened: the moves that were not refused, without Steal; init and plan only decode -/
inductive Ev (U : Nat)
  | init | address (a : Fin U) (k : Nat) | opn (N : Note T) | list (a : Fin U) (k : Nat) (N : Note T) (f : Nat)
  | plan (e : Entry U T) | release (e : Entry U T) (ch : Chain) (ep fee : Nat) | job (e : Entry U T) (j : Nat)
  | jobS (e : Entry U T) (j : Nat) | corrupt (a : Fin U)
/-- the terms that play and moveT show or decode -/
def Ev.terms : Ev U → List T
  | .init => (List.finRange U).map fun a => sigKey .h (E.sk a)
  | .address a k => [(Payee.addr a k).get E]
  | .opn N => [N.pk, N.v, N.ψ, N.rcm]
  | .list a k N f => [(f : T), ((E.K a).full E.H k N).nf E.H f]
  | .plan e => e.co E 7 0 :: (List.range e.q.n).map (e.co E 0)
  | .release e ch ep fee => (e.eff P E).A ++ (e.pairs P E ep).flatMap (fun p => [p.1, p.2]) ++
      [((e.change P E fee).tri .h).cm .h, anchorT P ch, (e.eff P E).tx .h]
  | .job e j => e.job P E j
  | .jobS e j => e.jobS P E j ++ [(e.plan P E).run.msg .h]
  | .corrupt a => [sigKey E.H (E.sk a), E.sk a]

def vr (a : Fin U) : T := .h .key [E.sk a, .w 4]
def akOf (a : Fin U) (b : T) : T := .h .ak [(E.K a).avk, b]
def pkOf (a : Fin U) (k : Nat) : T := (Payee.addr a k).get E
namespace Entry
variable (e : Entry U T)
/-- the numbered actions of cell j -/
def «at» (j : Nat) := chunk P (order E.H (E.K e.a) e.q e.z e.dec) j
def op (j : Nat) : Opening T := popen P E.H (E.K e.a) e.q e.z e.dec j
def βs (j : Nat) : List T := (dcell P E.H (E.K e.a) e.q e.z e.dec j).β
def γ (j : Nat) : T := (e.cell P E j).γ
def ρ : T := rho E.H (E.K e.a) e.q e.z e.dec
def pad (i : Nat) : T := .h .pad [e.ρ E, e.co E 2 i]
def pred (j : Nat) : Nat := (j + e.q.c P - 1) % e.q.c P
/-- the note of action i, an output to pk -/
def note (i : Nat) (x : T × Nat) : Note T := ⟨x.1, x.2, e.pad E i, e.co E 3 i⟩
def chg (fee : Nat) : Note T := ⟨e.q.pks, e.q.w - fee, (e.op P E (e.q.c P - 1)).desc .h, e.co E 7 2⟩
/-- N is made by e -/
def Makes (N : Note T) : Prop := (∃ i x, e.q.acts[i]? = some (.inr x) ∧ N = e.note E i x) ∨ ∃ fee, N = e.chg P E fee
end Entry
/-- Open, or a Job that spends the note -/
def Tells (ev : Ev U) (N : Note T) : Prop := ev = .opn N ∨ ∃ e j k i, ev = .job e j ∧ (.inl (k, N), i) ∈ e.at P E j

/-- the leak table: what each event shows; the first three rows are the decoded nodes -/
inductive Row (ps : List (Entry U T)) : Ev U → T → Prop
  | decR a : Row ps .init (sigKey .h (E.sk a))
  | mask e : Row ps (.plan e) (e.co E 7 0)
  | ord e i : Row ps (.plan e) (e.co E 0 i)
  | sk a : Row ps (.corrupt a) (E.sk a)
  | nk e j k N i : (.inl (k, N), i) ∈ e.at P E j → Row ps (.job e j) ((E.K e.a).nk k)
  | γ e j : Row ps (.job e j) (e.γ P E j)
  | γS e j : Row ps (.jobS e j) (e.γ P E j)
  | rk e j : Row ps (.job e j) (e.op P E (e.pred P j)).rk
  | s e j x i : (.inr x, i) ∈ e.at P E j → Row ps (.job e j) (e.co E 2 i)
  | rcm ev e i x : e ∈ ps → e.q.acts[i]? = some (.inr x) → Tells P E ev (e.note E i x) → Row ps ev (e.co E 3 i)
  | ψ ev e i x : e ∈ ps → Tells P E ev (e.note E i x) → Row ps ev (e.pad E i)
  | rcmC ev e fee : e ∈ ps → Tells P E ev (e.chg P E fee) → Row ps ev (e.co E 7 2)
  | ψC ev e fee : e ∈ ps → Tells P E ev (e.chg P E fee) → Row ps ev ((e.op P E (e.q.c P - 1)).desc .h)
  | κ e j x i : (.inr x, i) ∈ e.at P E j → Row ps (.job e j) ((e.note E i x).tri .h).κ
  | κC e j : j + 1 = e.q.c P → Row ps (.job e j) ((e.chg P E 0).tri .h).κ
  | r e j : Row ps (.jobS e j) (sigKey .h (E.sk e.a))
  | β e j k N i : (.inl (k, N), i) ∈ e.at P E j → Row ps (.jobS e j) ((E.K e.a).β k)
  | β4 e j x i : (.inr x, i) ∈ e.at P E j → Row ps (.jobS e j) (e.co E 4 i)
  | β5 e j i : e.co E 5 i ∈ e.βs P E j → Row ps (.jobS e j) (e.co E 5 i)
  | θ e j x i : (x, i) ∈ e.at P E j → Row ps (.job e j) (e.co E 1 i)
  | τ e : Row ps (.job e (clearAt P E.H (E.K e.a) e.q e.z e.dec)) (e.co E 7 1)
  | ak e j b : b ∈ e.βs P E j → Row ps (.job e j) (akOf E e.a b)
  | pk a k : Row ps (.address a k) (pkOf E a k)
  | pkO N a k : N.pk = pkOf E a k → Row ps (.opn N) (pkOf E a k)
  | ρ e j : Row ps (.job e j) (e.ρ E)
  | B e j : Row ps (.job e j) (e.op P E (e.pred P j)).B
  | rest e j : Row ps (.jobS e j) ((e.op P E j).rest .h)
  | A e ch ep fee j : j < e.q.c P → Row ps (.release e ch ep fee) ((e.op P E j).desc .h)
  | pad e ch ep fee i x : e.q.acts[i]? = some (.inr x) → Row ps (.release e ch ep fee) (e.pad E i)
  | tx e j : Row ps (.jobS e j) ((e.eff P E).tx .h)
  | cm e ch ep fee i x : e.q.acts[i]? = some (.inr x) → Row ps (.release e ch ep fee) (((e.note E i x).tri .h).cm .h)
  | cmC e ch ep fee : Row ps (.release e ch ep fee) (((e.chg P E fee).tri .h).cm .h)
  | nf a k N f : Row ps (.list a k N f) (((E.K a).full .h k N).nf .h f)
  | nfR e ch ep fee k N f : (k, N) ∈ e.q.ins → f = ep ∨ f = ep + 1 →
      Row ps (.release e ch ep fee) (((E.K e.a).full .h k N).nf .h f)

def PkOk (x : T) : Prop := x.IsW ∨ ∃ a k, x = pkOf E a k
def NoteOk (ps : List (Entry U T)) (N : Note T) : Prop :=
  PkOk E N.pk ∧ ((N.ψ.IsW ∧ N.rcm.IsW) ∨ ∃ e ∈ ps, e.Makes P E N)
def Ev.Ok (ps : List (Entry U T)) : Ev U → Prop
  | .opn N => NoteOk P E ps N
  | .plan e | .release e .. => e ∈ ps
  | .job e j | .jobS e j => e ∈ ps ∧ j < e.q.c P
  | _ => True
abbrev Kn (n : T → T) (x : T) : Prop := (n x).IsW
/-- Leak between two moves, off Bad: plans ps, events log -/
structure Pre (ω : K Tag Nat → Nat) (L : List (T × Nat)) (ans : List Nat) (n : T → T)
    (ps : List (Entry U T)) (log : List (Ev U)) : Prop where
  fix : Fix ω L ans n
  drawn : ∀ x ∈ L, ∃ ev ∈ log, x.1 ∈ ev.terms P E
  shown : ∀ ev ∈ log, ev.Ok P E ps ∧ ∀ x ∈ ev.terms P E, Kn n x
  z : ∀ e ∈ ps, (∃ i, e.z = .atom (2 * i + 1)) ∨ .corrupt e.a ∉ log
  ins : ∀ e ∈ ps, 1 ≤ e.q.n ∧ ∀ x ∈ e.q.ins, NoteOk P E ps x.2 ∧ n x.2.pk = n (pkOf E e.a x.1)
/-- and a plan has one name: entries whose coins are one node are equal -/
structure Log (ω : K Tag Nat → Nat) (L : List (T × Nat)) (ans : List Nat) (n : T → T)
    (ps : List (Entry U T)) (log : List (Ev U)) : Prop extends Pre P E ω L ans n ps log where
  one : ∀ e ∈ ps, ∀ e' ∈ ps, Same n (e.co E 0 0) (e'.co E 0 0) → e = e'
instance {ω L ans n ps log} : Coe (Log P E ω L ans n ps log) (Pre P E ω L ans n ps log) := ⟨Log.toPre⟩
end PrunedLedger
