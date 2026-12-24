import NodeHiding.SeededDraws
/-! Seeded draws with a branch secret. Definitions.  X holds in and the secret; pub x is in. -/
open Finset Classical
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
variable {Ω P V Rq Rc Nm X Y Str Wd Dg Seed Sd Os Tb Key D₁ D₂ : Type} {cap : ℕ}
  (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap) (pub : X → Y) (g : Side Ω P V Rq Rc Nm Str Os X cap)
  (att : X → D₁ → D₂ → Rc)

/-- the seed reads in only; the outer words fix the secret -/
structure Rows.Secret : Prop where
  dg : ∀ x x', pub x = pub x' → R.dg x = R.dg x'
  tb : ∀ x x' d, pub x = pub x' → R.tb x d = R.tb x' d → x = x'

namespace Side
/-- alike does not compare the secret; equal does -/
def alike' (q : Rq) := (g.name q, g.given R q, pub (g.inp q))
variable [Finite Nm] [Finite X] [Finite Y] [Finite Str] [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb]
  [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]
def col' : ℝ := g.μ.E fun ω =>
  let l := fun F : _ → Tab Sd Os Tb D₁ D₂ cap => (g.A ω).asked g.h fun q => g.ans R att (F (g.alike' R pub q)) q
  ((unif _).Pr fun F => ∃ q ∈ l F, ∃ q' ∈ l F, g.name q = g.name q' ∧ g.given R q = g.given R q' ∧
    pub (g.inp q) ≠ pub (g.inp q') ∧ R.dg (g.inp q) = R.dg (g.inp q'))
  + (unif _).Pr fun F => ∃ q ∈ l F, ¬ Function.Injective fun i => ((F (g.alike' R pub q)).1 i).1
def fresh' : Law Bool := g.μ.bind fun ω => (unif ((_ × Fin cap → D₁) × (_ × Fin cap → D₂))).map fun F =>
  (g.A ω).eval g.h fun q => att (g.inp q) (F.1 (g.alike' R pub q, g.idx q)) (F.2 (g.equal R q, g.idx q))
end Side
end NodeHiding
