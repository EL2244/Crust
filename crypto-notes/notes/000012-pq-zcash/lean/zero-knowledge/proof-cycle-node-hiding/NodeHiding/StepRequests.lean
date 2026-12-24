import NodeHiding.StepPrograms
/-! The game of seeded draws with requests for steps. Definitions. -/
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding

/-- a request: the name of a hidden string, the two given ones of hk, cw, os₁, B(os₂), and two inputs -/
structure Asker (Ω P V Rq An Nm Str Os X : Type) where
  μ : Law Ω
  A : Ω → Adv P V Rq An Bool
  h : P → V
  ty : Nm → Fin 3
  name : Rq → Nm
  raw : Rq → Str × Str
  os : Rq → Os
  inp : Bool → Rq → X

/-- side b, each step asked attempt by attempt -/
def Asker.side {Ω P V Rq Rc Ob Nm Str Os X : Type} (a : Asker Ω P V Rq (List Rc × Option Ob) Nm Str Os X)
    (res : Rq → Rc → Option Ob) (cap : ℕ) (b : Bool) : Side Ω P V (Rq × Fin cap) Rc Nm Str Os X cap :=
  ⟨a.μ, fun ω => steps res (List.finRange cap) (a.A ω), a.h, a.ty, fun q => a.name q.1, fun q => a.raw q.1,
    fun q => a.os q.1, Prod.snd, fun q => a.inp b q.1⟩
end NodeHiding
