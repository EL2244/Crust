import NodeHiding.OperationPrograms
import NodeHiding.SecretSeededDraws
/-! Unseen inner steps with a branch secret outside in; lines for a test. Definitions. -/
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
variable {Ω P V Rq Rq' Rc Ob Nm X Y Str Wd Dg Seed Sd Os Tb Key D₁ D₂ I J : Type} {cap : ℕ}
  (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap) (pub : X → Y) (att : X → D₁ → D₂ → Rc)
  [Finite Nm] [Finite X] [Finite Y] [Finite Str] [Finite Os] [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]

/-- chance of an event of the answers on uniform draws that repeat by pattern (the game fresh') -/
def Side.chance' (g : Side Ω P V Rq Rc Nm Str Os X cap) (p : Ω → (Rq → Rc) → Prop) : ℝ :=
  g.μ.E fun ω => (unif ((_ × Fin cap → D₁) × (_ × Fin cap → D₂))).Pr fun F =>
    p ω fun q => att (g.inp q) (F.1 (g.alike' R pub q, g.idx q)) (F.2 (g.equal R q, g.idx q))

variable (G : OpGame Ω P V Rq Rq' Rc Ob Nm Str Os X I J) (res : Rq → Rc → Option Ob) (b : Bool)
/-- P_b -/
def OpGame.fail' : ℝ := (G.side res cap b).chance' R pub att fun ω a =>
  (host res (List.finRange cap) (G.op b) (cutA (G.A ω))).eval G.h a = none
/-- the class term of col -/
def OpGame.col' : ℝ := (G.side res cap b).chance' R pub att fun ω a =>
  let g := G.side res cap b
  let l := (host res (List.finRange cap) (G.op b) (cutA (G.A ω))).asked G.h a
  ∃ q ∈ l, ∃ q' ∈ l, ¬ ((g.equal R q' = g.equal R q ↔ G.cls q'.1 = G.cls q.1) ∧
    (g.alike' R pub q' = g.alike' R pub q ↔ (G.cls q'.1).1 = (G.cls q.1).1))

abbrev Tab3 := Tab Unit Unit Unit (ZMod 3) (ZMod 3) 1
/-- ideal lines that read the secret nowhere -/
def blindRows : Rows (ZMod 3) (Option Tab3) Tab3 Unit Tab3 Unit Unit Unit (ZMod 3) (ZMod 3) (ZMod 3) 1 :=
  ⟨some, fun _ => (), fun _ _ => none, fun o _ _ => o.getD 0, Prod.fst, fun _ _ => (), Prod.snd, id⟩
/-- the proof is the secret under a one-time pad -/
def padTwo : Two Unit (ZMod 3) (ZMod 3) (ZMod 3) (ZMod 3) (ZMod 3 × ZMod 3) Unit :=
  ⟨fun _ _ => True, fun _ _ d => d, fun _ i d d' => (d, i + d'), fun _ _ => some ()⟩
end NodeHiding
