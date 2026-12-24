import MaskedHiding.SeededCoinDefs
/-! The seeded leaf on a uniform table.  DEFINITIONS ONLY. -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

/-- H is a pair: its values at points (seed, fresh, digest, tag) of mask calls, and at all other
points Pt.  Digest and attempt read the second part; an attempt's draws are one value per tag. -/
structure Rom (Pt Val Rq Rc NS NF Wd In Dg Tag : Type) where
  A : Adv ((Wd × Wd × Dg × Tag) ⊕ Pt) Val Rq Rc Bool
  name : Rq → NS ⊕ NF
  o : Rq → Wd
  inp : Rq → In
  dg : (Pt → Val) → In → Dg
  att : (Pt → Val) → In → (Tag → Val) → Rc

namespace Rom
variable {Pt Val Rq Rc NS NF Wd In Dg Tag σ : Type} [Finite Pt] [Finite Val] [Nonempty Val]
  [Finite NS] [Finite NF] [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite Tag]
  (g : Rom Pt Val Rq Rc NS NF Wd In Dg Tag)

/-- (seed, fresh) of a request, for hidden words κ -/
def words (κ : NS ⊕ NF → Wd) (q : Rq) : Wd × Wd :=
  match g.name q with
  | .inl n => (κ (.inl n), g.o q)
  | .inr n => (g.o q, κ (.inr n))

/-- Real: the seeded game with one input; adversary and prover read one uniform H -/
def real : Law Bool := (unif (NS ⊕ NF → Wd)).bind fun κ =>
  (unif ((Wd × Wd × Dg × Tag → Val) × (Pt → Val))).map fun H => g.A.eval (Sum.elim H.1 H.2) fun q =>
    g.att H.2 (g.inp q) fun t => H.1 ((g.words κ q).1, (g.words κ q).2, g.dg H.2 (g.inp q), t)

/-- the same data as a seeded game (for pattern and col) -/
def seeded : Seeded ((Wd × Wd × Dg × Tag → Val) × (Pt → Val)) ((Wd × Wd × Dg × Tag) ⊕ Pt) Val Rq Rc
    NS NF Wd In Dg (Tag → Val) :=
  ⟨unif _, fun _ => g.A, fun H => Sum.elim H.1 H.2, g.name, g.o, g.inp, fun H => g.dg H.2,
    fun H => g.att H.2⟩

/-- Ideal: Sim with state s (H' = rd H s), replaying repeats; mask points are never written -/
def ideal (s₀ : σ) (rd : (Pt → Val) → σ → Pt → Val) (Sim : (Pt → Val) → σ → In → Law (Rc × σ)) :
    Law Bool :=
  (unif ((Wd × Wd × Dg × Tag → Val) × (Pt → Val))).bind fun H =>
    g.A.play (fun t => Sum.elim H.1 (rd H.2 t.1)) (replay g.seeded.tri g.inp (Sim H.2)) (s₀, [])
end Rom

/-- a true-coin bound ε for all adversaries within the budgets -/
def TrueCoin {Pt Val In Rc D σ : Type} [Finite Pt] [Finite Val] [Nonempty Val] [Finite D] [Nonempty D]
    (att : (Pt → Val) → In → D → Rc) (s₀ : σ) (rd : (Pt → Val) → σ → Pt → Val)
    (Sim : (Pt → Val) → σ → In → Law (Rc × σ)) (N C C' : ℕ) (ε : ℝ) : Prop :=
  ∀ B : Adv Pt Val In Rc Bool, B.Reqs N → B.Early C 0 → B.Calls C' →
    adv ((unif (Pt → Val)).bind fun H =>
        B.play (fun _ => H) (fun _ i => (unif D).map fun d => (att H i d, ())) ())
      ((unif (Pt → Val)).bind fun H => B.play (rd H) (Sim H) s₀) ≤ ε
end MaskedHiding
