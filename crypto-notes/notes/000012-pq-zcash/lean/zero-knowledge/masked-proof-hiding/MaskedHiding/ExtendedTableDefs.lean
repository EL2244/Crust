import MaskedHiding.QuantumSeededDefs
/-! The seeded leaf when the adversary reads an extended table. -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

/-- Values of H are (read part, unread part).  The adversary's points Pe (forward and backward) are
answered by ext of the table. -/
structure IRom (B Pe Ans Pt Rd Un Rq Rc NS NF Wd In Dg Tag : Type) [Fintype B] where
  A : QAdv B Pe Ans Rq Rc Bool
  ψ : Vec B
  ext : (Wd × Wd × Dg × Tag → Rd × Un) × (Pt → Rd × Un) → Pe → Ans
  name : Rq → NS ⊕ NF
  o : Rq → Wd
  inp : Rq → In
  dg : (Pt → Rd × Un) → In → Dg
  att : (Pt → Rd × Un) → In → (Tag → Rd) × Unit → Rc

namespace IRom
variable {B Pe Ans Pt Rd Un Rq Rc NS NF Wd In Dg Tag σ : Type} [Fintype B] [Finite Pt] [Finite Rd]
  [Nonempty Rd] [Finite Un] [Nonempty Un] [Finite NS] [Finite NF] [Finite Wd] [Nonempty Wd] [Finite Dg]
  [Finite Tag] (g : IRom B Pe Ans Pt Rd Un Rq Rc NS NF Wd In Dg Tag)

/-- an answer changes only if the table changes at one point z, or takes one value y at a new point -/
def Local : Prop := ∀ H p, ∃ (z : Option (Wd × Wd × Dg × Tag)) (y : Rd × Un), ∀ G,
  g.ext (G, H.2) p ≠ g.ext H p → ∃ x, G x ≠ H.1 x ∧ (z = some x ∨ G x = y)

def words (κ : NS ⊕ NF → Wd) (q : Rq) : Wd × Wd :=
  match g.name q with
  | .inl n => (κ (.inl n), g.o q)
  | .inr n => (g.o q, κ (.inr n))

def real : ℝ := (unif (NS ⊕ NF → Wd)).E fun κ => (unif _).E fun H =>
  g.A.win (fun _ : Unit => g.ext H) (fun _ q => ret (g.att H.2 (g.inp q) (fun t =>
    (H.1 ((g.words κ q).1, (g.words κ q).2, g.dg H.2 (g.inp q), t)).1, ()), ())) () g.ψ

/-- the same data as a seeded game (for pattern and col) -/
def seeded : QSeeded B ((Wd × Wd × Dg × Tag → Rd × Un) × (Pt → Rd × Un)) Pe Ans Rq Rc NS NF Wd In Dg
    ((Tag → Rd) × Unit) :=
  ⟨unif _, g.A, g.ψ, g.ext, g.name, g.o, g.inp, fun H => g.dg H.2, fun H => g.att H.2⟩
end IRom
end MaskedHiding
