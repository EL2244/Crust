import MaskedHiding.QuantumAdversaryDefs
import MaskedHiding.SeededCoinDefs
/-! The seeded leaf on a uniform table, for quantum adversaries. -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

namespace QAdv
variable {B Pt Val Rq Rc Out σ : Type} [Fintype B]
/-- chance of output 1 against a state that only requests change -/
def win (rd : σ → Pt → Val) (O : σ → Rq → Law (Rc × σ)) (A : QAdv B Pt Val Rq Rc Bool) (s : σ)
    (ψ : Vec B) : ℝ := A.val rd (fun s _ => s) O (fun o _ => if o = true then 1 else 0) s ψ
/-- d rounds, T' queries, C' calls, N requests in all -/
def Total (A : QAdv B Pt Val Rq Rc Out) (d T' C' N : ℕ) : Prop :=
  A.Bud (fun _ : Unit => True) (fun s _ => s) (fun s _ _ => s) () d T' C' N
/-- with t queries and c calls so far, at most T and C are made before any request -/
def Early (T C : ℕ) : QAdv B Pt Val Rq Rc Out → ℕ → ℕ → Prop
  | done _, _, _ => True
  | call _ k, t, c => ∀ y, Early T C (k y) t (c + 1)
  | req _ k, t, c => t ≤ T ∧ c ≤ C ∧ ∀ r, Early T C (k r) t c
  | query Q k, t, c => Early T C k (t + Q.s) c
  | meas _ _ _ k, t, c => ∀ i, Early T C (k i) t c
end QAdv

/-- as Rom, with a quantum adversary A that starts in ψ -/
structure QRom (B Pt Val Rq Rc NS NF Wd In Dg Tag : Type) [Fintype B] where
  A : QAdv B ((Wd × Wd × Dg × Tag) ⊕ Pt) Val Rq Rc Bool
  ψ : Vec B
  name : Rq → NS ⊕ NF
  o : Rq → Wd
  inp : Rq → In
  dg : (Pt → Val) → In → Dg
  att : (Pt → Val) → In → (Tag → Val) → Rc

namespace QRom
variable {B Pt Val Rq Rc NS NF Wd In Dg Tag σ : Type} [Fintype B] [Finite Pt] [Finite Val] [Nonempty Val]
  [Finite NS] [Finite NF] [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite Tag] [Finite In]
  (g : QRom B Pt Val Rq Rc NS NF Wd In Dg Tag)

def tri (q : Rq) : (NS ⊕ NF) × Wd × In := (g.name q, g.o q, g.inp q)
def words (κ : NS ⊕ NF → Wd) (q : Rq) : Wd × Wd :=
  match g.name q with
  | .inl n => (κ (.inl n), g.o q)
  | .inr n => (g.o q, κ (.inr n))

/-- chance of output 1 in Real -/
def real : ℝ := (unif (NS ⊕ NF → Wd)).E fun κ =>
  (unif ((Wd × Wd × Dg × Tag → Val) × (Pt → Val))).E fun H =>
    g.A.win (fun _ : Unit => Sum.elim H.1 H.2) (fun _ q => ret (g.att H.2 (g.inp q) fun t =>
      H.1 ((g.words κ q).1, (g.words κ q).2, g.dg H.2 (g.inp q), t), ())) () g.ψ

/-- chance of output 1 in Ideal -/
def ideal (s₀ : σ) (rd : (Pt → Val) → σ → Pt → Val) (Sim : (Pt → Val) → σ → In → Law (Rc × σ)) : ℝ :=
  (unif ((Wd × Wd × Dg × Tag → Val) × (Pt → Val))).E fun H =>
    g.A.win (fun t => Sum.elim H.1 (rd H.2 t.1)) (replay g.tri g.inp (Sim H.2)) (s₀, []) g.ψ

/-- chance of an event p of the list of requests, in the game with uniform draws for each key -/
def chance {I : Type} [Finite I] (key : (Pt → Val) → Rq → I) (p : (Pt → Val) → List Rq → Prop) : ℝ :=
  (unif ((Wd × Wd × Dg × Tag → Val) × (Pt → Val))).E fun H => (unif (I → Tag → Val)).E fun F =>
    g.A.val (fun _ => Sum.elim H.1 H.2) (fun l _ => l)
      (fun l q => ret (g.att H.2 (g.inp q) (F (key H.2 q)), q :: l)) (fun _ l => if p H.2 l then 1 else 0) [] g.ψ

def col : ℝ := g.chance (fun _ => g.tri) fun H l => ∃ q ∈ l, ∃ q' ∈ l,
  g.name q = g.name q' ∧ g.o q = g.o q' ∧ g.inp q ≠ g.inp q' ∧ g.dg H (g.inp q) = g.dg H (g.inp q')
end QRom

/-- a true-coin bound ε for all quantum adversaries on B within the budgets -/
def TrueCoinQ (B : Type) [Fintype B] {Pt Val In Rc D σ : Type} [Finite Pt] [Finite Val] [Nonempty Val]
    [Finite D] [Nonempty D] (att : (Pt → Val) → In → D → Rc) (s₀ : σ) (rd : (Pt → Val) → σ → Pt → Val)
    (Sim : (Pt → Val) → σ → In → Law (Rc × σ)) (d T C T' C' N : ℕ) (ε : ℝ) : Prop :=
  ∀ (A : QAdv B Pt Val In Rc Bool) (ψ : Vec B), ‖ψ‖ = 1 → A.Total d T' C' N → A.Early T C 0 0 →
    |((unif (Pt → Val)).E fun H =>
        A.win (fun _ => H) (fun _ i => (unif D).map fun d => (att H i d, ())) () ψ)
      - (unif (Pt → Val)).E fun H => A.win (rd H) (Sim H) s₀ ψ| ≤ ε
end MaskedHiding
