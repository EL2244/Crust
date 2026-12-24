import NodeHiding.SeededDraws
/-! Unseen inner steps. Definitions. -/
open Finset Classical
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
variable {P V Rq Rq' Rc : Type}

/-- H runs A until it halts (output none).  Requests match by m; if skip holds, H may also make requests
whose answers A never sees. -/
inductive Runs (m : Rq → Rq' → Prop) (skip : Prop) : Adv P V Rq Rc (Option Bool) → Adv P V Rq' Rc Bool → Prop
  | halt (A) : Runs m skip (.done none) A
  | done (o) : Runs m skip (.done (some o)) (.done o)
  | call (x k k') : (∀ y, Runs m skip (k y) (k' y)) → Runs m skip (.call x k) (.call x k')
  | req (q q' k k') : m q q' → (∀ r, Runs m skip (k r) (k' r)) → Runs m skip (.req q k) (.req q' k')
  | inner (q k A) : skip → (∀ r, Runs m skip (k r) A) → Runs m skip (.req q k) A

variable {Ω Nm X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ I J : Type} {cap : ℕ}
  (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap) (g : Side Ω P V Rq Rc Nm Str Os X cap)

/-- One side of the game of unseen inner steps.  g.A is host and adversary together, asking all hiding attempts; H is g.A cut at the
first failure of an inner step, so it asks valid inputs only; A is the adversary alone, which sees last
attempts only.  s names the class of alike steps (with the attempt's number) and of equal steps, s' does
so for A's requests; a class fixes id and root. -/
structure Ops {St : Type} (ok : X → Prop) (st : X → St) (σ : I → St) (A : Ω → Adv P V Rq' Rc Bool) (s' : Rq' → I × J) where
  H : Ω → Adv P V {q // ok (g.inp q)} Rc (Option Bool)
  s : Rq → I × J
  cut : ∀ ω, Runs (fun q q' => q.1 = q') False (H ω) (g.A ω)
  seen : ∀ ω, Runs (fun q q' => s q.1 = s' q') True (H ω) (A ω)
  stmt : ∀ q, σ (s q).1 = st (g.inp q)

variable {g} {St : Type} {ok : X → Prop} {st : X → St} {σ : I → St} {A : Ω → Adv P V Rq' Rc Bool} {s' : Rq' → I × J}
  (o : Ops g ok st σ A s') (att : X → D₁ → D₂ → Rc)
  [Finite Nm] [Finite X] [Finite Str] [Finite Os] [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]
/-- chance of an event of the answers on uniform draws (the game fresh) -/
def Side.chance (g : Side Ω P V Rq Rc Nm Str Os X cap) (p : Ω → (Rq → Rc) → Prop) : ℝ :=
  g.μ.E fun ω => (unif ((_ × Fin cap → D₁) × (_ × Fin cap → D₂))).Pr fun F =>
    p ω fun q => att (g.inp q) (F.1 (g.alike R q, g.idx q)) (F.2 (g.equal R q, g.idx q))
/-- P_b -/
def Ops.fail : ℝ := g.chance R att fun ω a => (o.H ω).eval g.h (fun q => a q.1) = none
/-- classes and bytes give different patterns on two requests -/
def Ops.Differ (q q' : Rq) : Prop :=
  ¬ ((((g.equal R q, g.idx q) = (g.equal R q', g.idx q')) ↔ o.s q = o.s q') ∧
    (((g.alike R q, g.idx q) = (g.alike R q', g.idx q')) ↔ (o.s q).1 = (o.s q').1))
/-- the class term of col -/
def Ops.col : ℝ := g.chance R att fun ω a =>
  ∃ q ∈ (o.H ω).asked g.h fun q => a q.1, ∃ q' ∈ (o.H ω).asked g.h fun q => a q.1, o.Differ R q'.1 q.1
end NodeHiding
