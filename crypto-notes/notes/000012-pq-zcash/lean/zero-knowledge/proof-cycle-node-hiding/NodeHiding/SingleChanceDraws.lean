import NodeHiding.SecretSeededDraws
import NodeHiding.StepRequests
/-! Seeded draws: col as one chance; requests for steps with strings by side. Definitions. -/
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
variable {Ω P V Rq Rc Ob Nm X Y Str Wd Dg Seed Sd Os Tb Key D₁ D₂ : Type} {cap : ℕ}

/-- the digest collides under a repeated name, or two sd_i of a seed agree -/
def Side.col1 [Finite Nm] [Finite Y] [Finite Str] [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite D₁]
    [Nonempty D₁] [Finite D₂] [Nonempty D₂] (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap) (pub : X → Y)
    (g : Side Ω P V Rq Rc Nm Str Os X cap) (att : X → D₁ → D₂ → Rc) : ℝ :=
  g.μ.E fun ω => (unif (_ → Tab Sd Os Tb D₁ D₂ cap)).Pr fun F =>
    let l := (g.A ω).asked g.h fun q => g.ans R att (F (g.alike' R pub q)) q
    ∃ q ∈ l, (∃ q' ∈ l, g.name q' = g.name q ∧ pub (g.inp q') ≠ pub (g.inp q) ∧ R.dg (g.inp q') = R.dg (g.inp q)) ∨
      ¬ Function.Injective fun i => ((F (g.alike' R pub q)).1 i).1

/-- side b gives the strings raw b -/
def Asker.side' (a : Asker Ω P V Rq (List Rc × Option Ob) Nm Str Os X) (raw : Bool → Rq → Str × Str)
    (res : Rq → Rc → Option Ob) (cap : ℕ) (b : Bool) : Side Ω P V (Rq × Fin cap) Rc Nm Str Os X cap :=
  {a.side res cap b with raw := fun q => raw b q.1}
end NodeHiding
