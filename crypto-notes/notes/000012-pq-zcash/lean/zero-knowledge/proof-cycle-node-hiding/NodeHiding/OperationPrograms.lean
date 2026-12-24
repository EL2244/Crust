import NodeHiding.StepPrograms
import NodeHiding.UnseenInnerSteps
/-! Operations as programs over hiding steps. -/
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
variable {P V Rq Rq' Rc Ob An Out N : Type}

/-- An operation.  Plain steps are computed inside k; fail: a plain step fails, or the result is refused. -/
inductive Prg (Rq Ob : Type)
  | last (q : Rq)
  | inner (q : Rq) (k : Ob → Prg Rq Ob)
  | fail
def Prg.Last (p : Rq → Prop) : Prg Rq Ob → Prop
  | last q => p q
  | inner _ k => ∀ o, (k o).Last p
  | fail => True

/-- run an operation; the answer is all records of the last step, or none if an inner step fails -/
def Prg.ask (res : Rq → Rc → Option Ob) (l : List N) :
    Prg Rq Ob → (Option (List Rc × Option Ob) → Adv P V (Rq × N) Rc Out) → Adv P V (Rq × N) Rc Out
  | last q, k => stepAsk (res q) q l fun o => k (some o)
  | inner q c, k => stepAsk (res q) q l fun o => match o.2 with
    | none => k none
    | some ob => (c ob).ask res l k
  | fail, k => k none
/-- host and adversary together -/
def host (res : Rq → Rc → Option Ob) (l : List N) (op : Rq' → Prg Rq Ob) :
    Adv P V Rq' (Option (List Rc × Option Ob)) Out → Adv P V (Rq × N) Rc Out
  | .done o => .done o
  | .call x k => .call x fun y => host res l op (k y)
  | .req q k => (op q).ask res l fun a => host res l op (k a)
/-- the adversary, halted at the first failure -/
def cutA : Adv P V Rq' (Option An) Out → Adv P V Rq' (Option An) (Option Out)
  | .done o => .done (some o)
  | .call x k => .call x fun y => cutA (k y)
  | .req q k => .req q fun a => if a.isSome then cutA (k a) else .done none

/-- The game of unseen inner steps.  Rq: hiding steps with their strings, input and class (alike, then equal);
op b q: the operation of request q on side b. -/
structure OpGame (Ω P V Rq Rq' Rc Ob Nm Str Os X I J : Type) where
  μ : Law Ω
  A : Ω → Adv P V Rq' (Option (List Rc × Option Ob)) Bool
  h : P → V
  ty : Nm → Fin 3
  name : Rq → Nm
  raw : Rq → Str × Str
  os : Rq → Os
  inp : Rq → X
  cls : Rq → I × J
  op : Bool → Rq' → Prg Rq Ob

namespace OpGame
variable {Ω Nm X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ I J : Type} {cap : ℕ}
  (G : OpGame Ω P V Rq Rq' Rc Ob Nm Str Os X I J) (res : Rq → Rc → Option Ob)
def side (cap : ℕ) (b : Bool) : Side Ω P V (Rq × Fin cap) Rc Nm Str Os X cap :=
  ⟨G.μ, fun ω => host res (List.finRange cap) (G.op b) (G.A ω), G.h, G.ty, fun q => G.name q.1, fun q => G.raw q.1,
    fun q => G.os q.1, Prod.snd, fun q => G.inp q.1⟩
variable (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap) (att : X → D₁ → D₂ → Rc) (b : Bool)
  [Finite Nm] [Finite X] [Finite Str] [Finite Os] [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]
/-- P_b, on uniform draws -/
def fail : ℝ := (G.side res cap b).chance R att fun ω a =>
  (host res (List.finRange cap) (G.op b) (cutA (G.A ω))).eval G.h a = none
/-- the class term of col: before a failure, two steps on which classes and bytes give other patterns -/
def col : ℝ := (G.side res cap b).chance R att fun ω a =>
  let g := G.side res cap b
  let l := (host res (List.finRange cap) (G.op b) (cutA (G.A ω))).asked G.h a
  ∃ q ∈ l, ∃ q' ∈ l, ¬ ((g.equal R q' = g.equal R q ↔ G.cls q'.1 = G.cls q.1) ∧
    (g.alike R q' = g.alike R q ↔ (G.cls q'.1).1 = (G.cls q.1).1))
end OpGame
end NodeHiding
