import WalkPrivacy.CallListDefs
import Ledger.ForgeryBoundLemmas
/-! For stray_forms: the machine 𝓜, the extraction condition, Rw, the finder, the forger and their chances. -/
open Classical
noncomputable section
namespace WalkPrivacy
open Reproofs Law MaskedHiding NodeHiding
open PrunedLedger (Params Scheme Pair Rec Hon Box Env Entry Form WForm Call Hash Run)
open PrunedLedger.Forge (AdvY hostKeys)
variable {U : ℕ} (P : Params) (S : Scheme ℕ) (H : Hash ℕ)

/-- a machine that may send requests to devices -/
inductive Dev (U : ℕ) (α : Type) | ret (x : α) | ask (a : Fin U) (R : Run ℕ) (k : Option ℕ → Dev U α)
/-- the device with seed sk -/
def reply (sk : ℕ) (R : Run ℕ) : Option ℕ :=
  (PrunedLedger.Forge.toSign P H (S.pub (PrunedLedger.sigKey H sk)) R).map (S.sign (PrunedLedger.sigKey H sk))
/-- its end, and all replies -/
def Dev.run {α} (sk : Fin U → ℕ) : Dev U α → List (Option ℕ) → α × List (Option ℕ)
  | .ret x, l => (x, l)
  | .ask a R k, l => (k (reply P S H (sk a) R)).run sk (reply P S H (sk a) R :: l)
/-- run it, then name an account and a witnessed form from end and replies -/
def Dev.names {α} (f : α → List (Option ℕ) → Fin U × WForm) : Dev U α → List (Option ℕ) → AdvY U
  | .ret x, l => .out (f x l).1 (f x l).2
  | .ask a R k, l => .ask a R fun r => (k r).names f (r :: l)
/-- its end, from the replies alone (oldest first) -/
def Dev.replay {α} : Dev U α → List (Option ℕ) → Option α
  | .ret x, _ => some x | .ask _ _ k, r :: l => (k r).replay l | _, [] => none
/-- what hosts make of avk, vr and their words z; no seed -/
def envH (k : Fin U → ℕ × ℕ) (z : ℕ → ℕ) : Env U ℕ := ⟨H, fun _ => 0, z, fun a =>
  ⟨(k a).1, H .key [(k a).2, 3], fun j => H .key [(k a).2, 1, j], fun j => H .key [(k a).2, 2, j]⟩⟩
/-- the signature on the plan released; kept in t from its first release, else asked of the device -/
def getSig {α} (E : Env U ℕ) (h : Hon U ℕ) (t : List (ℕ × ℕ)) (k : Option (ℕ × ℕ) → Dev U α) : Pair U → Dev U α
  | .release p .. => match t.lookup p, h.plans[p]? with
    | some sg, _ => k (some (p, sg))
    | none, some e => .ask e.a (e.plan P E).run fun r => k (r.map (p, ·))
    | _, _ => k none
  | _ => k none

/-- ext reads the coins of 𝓜, the host keys and the replies; Good: its tables are as the extraction condition says, for the one
stamp among the objects o of the move that holds the form.  Rw: dec is the fixed program. -/
structure Ext (U : ℕ) (C Tau Td Bk Tabs Brk : Type) where
  ext : C → (Fin U → ℕ × ℕ) → List (Option ℕ) → Tabs
  Good : Tau → Pair U → Bk → Form → Tabs → Prop
  dec : Tau → Pair U → Bk → Tabs → Form → WForm ⊕ Brk ⊕ Td
  IsBreak : Brk → Prop

variable {Q : ℕ} {Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob C Tabs Brk : Type}
  (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob)
/-- Rw with descent_extract: witnesses of V2 to V6 and S for every cell, or a break, or a preimage of τ -/
def Ext.R (x : Ext U C Tau Td Bk Tabs Brk) : Prop := ∀ τ m o t Y, x.Good τ m o Y t → w.chk τ m o →
  Y ∈ m.chains.flatten.flatten → Y.pairs ≠ [] → match x.dec τ m o t Y with
    | .inl W => W.toForm = Y ∧ Wits P S H W | .inr (.inl b) => x.IsBreak b | .inr (.inr td) => w.Fn td = τ

namespace World
/-- 𝓜 on host data E; a answers last steps.  It asks the device at the first release of a plan that is answered,
stops empty at a refusal or an invalid input, and stops at the first form that meets g. -/
def mach (g : Test U) (s : Bool) (τ : Tau) (ξ : Ξ) (E : Env U ℕ) (a : Rq Q St X Str Os → List Rc × Option Ob) :
    AdvB U Bk (List Rc × Option Ob) → Rec U → Hon U ℕ → Box → ℕ → List (ℕ × ℕ) → Dev U (End U Bk)
  | .out b, _, _, _, _, _ => .ret (.bit b)
  | .wit x y D k, R, h, B, n, t => mach g s τ ξ E a k R h (B.addV P E.H x y D) n t
  | .move m o k, R, h, B, n, t =>
    let cm := cmOf E.H ([false, true].flatMap fun t => (R.names t m).filterMap (R.plain t))
    let r := PrunedLedger.moveR P S E h B (m.move s)
    if ¬ (w.chk τ m o ∧ Counts P R B cm m) then .ret (.bit false)
    else match m.chains.flatten.flatten.find? fun Y => g s E h R cm Y with
      | some Y => .ret (.found R h m o Y)
      | none => match r.1 with
        | .form Y an => if hn : n < Q then getSig P E h t (fun sg => sg.elim (.ret .stop) fun sg =>
              let q := (⟨n, hn⟩, w.stm Y an, w.inner τ ξ E h ⟨n, hn⟩ m o sg.2)
              if ¬ w.ok τ q then .ret .stop
              else mach g s τ ξ E a (k r.1 (some (a q))) (R.after m r.1) r.2.1 r.2.2 (n + 1) (sg :: t)) m
          else .ret (.bit false)
        | _ => mach g s τ ξ E a (k r.1 none) (R.after m r.1) r.2.1 r.2.2 n t

variable {cap : ℕ} {Wd Dg Seed Sd Tb Key ν : Type} (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap)
/-- the seeded last step on the hidden strings κ, as in Side.real -/
def seeded (τ : Tau) (κ : Fin Q → Wd) (q : Rq Q St X Str Os) : List Rc × Option Ob :=
  stepD ((w.T τ).res q.2.1) (fun i =>
    let d := R.draws (R.tab (R.sd (q.2.2.2.1.1, q.2.2.2.1.2, R.hid (κ q.1)) q.2.2.1)) q.2.2.1 q.2.2.2.2 i
    w.att q.2.2.1 d.1 d.2) (List.finRange cap)
/-- the coins of 𝓜: τ, words (the z are those at odd atoms), ξ, hidden strings -/
abbrev Coins (Tau ν Ξ Wd : Type) (N Q : ℕ) := (Tau × (ν → Fin N) × Ξ) × (Fin Q → Wd)

variable {N : ℕ} (atom : ℕ → ν) (g : Test U) (s : Bool) (x : Ext U (Coins Tau ν Ξ Wd N Q) Tau Td Bk Tabs Brk)
  (c : Coins Tau ν Ξ Wd N Q)
def hostE (k : Fin U → ℕ × ℕ) : Env U ℕ := envH H k fun i => c.1.2.1 (atom (2 * i + 1))
def M (k : Fin U → ℕ × ℕ) : Dev U (End U Bk) :=
  w.mach P S g s c.1.1 c.1.2.2 (hostE H atom c k) (w.seeded R c.1.1 c.2) (w.A c.1.1) (.init (·.tx H)) ⟨[], [], []⟩ ⟨[], []⟩ 0 []
/-- the fixed program, on end and replies: a break named by dec, or by the finder on the list of calls -/
def finds (k : Fin U → ℕ × ℕ) : End U Bk → List (Option ℕ) → Option (Brk ⊕ Call × Call)
  | .found R h m o Y, l => match x.dec c.1.1 m o (x.ext c k l) Y with
    | .inl W => (PrunedLedger.finder H (calls P (hostE H atom c k) h R s W)).map .inr
    | .inr (.inl b) => some (.inl b) | _ => none
  | _, _ => none
/-- the preimage of τ that dec names -/
def inverts (k : Fin U → ℕ × ℕ) : End U Bk → List (Option ℕ) → Option Td
  | .found _ _ m o Y, l => (x.dec c.1.1 m o (x.ext c k l) Y).getRight?.bind Sum.getRight? | _, _ => none
/-- the forger: 𝓜, ext, dec, then the first account under whose key a witness of S was not signed -/
def forger [NeZero U] (k : Fin U → ℕ × ℕ) : AdvY U := (w.M P S H R atom g s c k).names (fun e l => match e with
  | .found R h m o Y => let W := (x.dec c.1.1 m o (x.ext c k l) Y).getLeft?.getD ⟨Y, [], []⟩
    (((List.finRange U).find? fun a => ¬ PrunedLedger.NoForgery H S (signed P (hostE H atom c k) h R) (k a).1 W).getD 0, W)
  | _ => (0, ⟨⟨⟨0, 0, 0, [], [], []⟩, 0, 0, [], 0, 0⟩, [], []⟩)) []

variable (sk : Fin U → Fin N)
def keysOf (a : Fin U) : ℕ × ℕ := hostKeys H S (sk a)
/-- end and replies of 𝓜 beside the devices with seeds sk -/
def ends := (w.M P S H R atom g s c (keysOf S H sk)).run P S H (fun a => sk a) []
/-- 𝓜 outputs and the extraction condition fails -/
def Fails : Prop := let e := w.ends P S H R atom g s c sk
  ∃ R h m o Y, e.1 = .found R h m o Y ∧ ¬ x.Good c.1.1 m o Y (x.ext c (keysOf S H sk) e.2)
def Breaks : Prop := let e := w.ends P S H R atom g s c sk
  ∃ b ∈ finds P H atom s x c (keysOf S H sk) e.1 e.2, b.elim x.IsBreak (PrunedLedger.Break H)
def Inverts : Prop := let e := w.ends P S H R atom g s c sk
  ∃ td ∈ inverts x c (keysOf S H sk) e.1 e.2, w.Fn td = c.1.1

variable (N) [NeZero N] [Finite ν] [Finite Tau] [Nonempty Tau] [Finite Wd] [Nonempty Wd]
/-- mean over the coins of 𝓜; chance over coins and uniform seeds -/
def avgC (f : Coins Tau ν Ξ Wd N Q → ℝ) : ℝ := (w.draw N (unif Tau)).E fun ω => (unif (Fin Q → Wd)).E fun κ => f (ω, κ)
def chance (p : Coins Tau ν Ξ Wd N Q → (Fin U → Fin N) → Prop) : ℝ := w.avgC N fun c => (unif (Fin U → Fin N)).Pr (p c)
variable {N} [NeZero U]
/-- the forgery reductions for account i, run on the forger with the coins of 𝓜 drawn: the chance of forging under
one key, and the advantage against H_key as a PRF -/
def euf (i : Fin U) : ℝ := w.avgC N fun c =>
  PrunedLedger.Forge.advEuf P H S (fun k => (w.forger P S H R atom g s x c k).names H S (fun a => (k a).1) []) N i
def kprf (i : Fin U) : ℝ := w.avgC N fun c =>
  PrunedLedger.Forge.advPrf P H S (fun k => (w.forger P S H R atom g s x c k).names H S (fun a => (k a).1) []) N i
/-- Rw, and bounds on the chances that the extraction condition fails, of a break, and of these two -/
structure Priced (fail brk e₁ e₂ : ℝ) : Prop where
  rows : x.R P S H w
  fail : w.chance N (w.Fails P S H R atom g s x) ≤ fail
  brk : w.chance N (w.Breaks P S H R atom g s x) ≤ brk
  euf : ∀ i, w.euf P S H R atom g s x i ≤ e₁
  kprf : ∀ i, w.kprf P S H R atom g s x i ≤ e₂
end World
/-- the seeds of accounts are distinct atoms, and no z -/
def Apart (U : ℕ) {ν : Type} (atom : ℕ → ν) : Prop :=
  (Function.Injective fun a : Fin U => atom (2 * a)) ∧ ∀ (a : Fin U) i, atom (2 * a) ≠ atom (2 * i + 1)
end WalkPrivacy
