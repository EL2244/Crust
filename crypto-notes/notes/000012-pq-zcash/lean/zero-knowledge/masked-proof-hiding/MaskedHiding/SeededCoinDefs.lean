import MaskedHiding.AdversaryGame
/-! Seeded coins: runs on fixed tables, patterns, replay, worlds.  DEFINITIONS ONLY. -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

namespace Adv
variable {Pt Val Rq Rc Out : Type}
/-- output when calls are answered by h and requests by a -/
def eval (h : Pt → Val) (a : Rq → Rc) : Adv Pt Val Rq Rc Out → Out
  | done o => o
  | call x k => eval h a (k (h x))
  | req q k => eval h a (k (a q))
/-- the requests of that run -/
def asked (h : Pt → Val) (a : Rq → Rc) : Adv Pt Val Rq Rc Out → List Rq
  | done _ => []
  | call x k => asked h a (k (h x))
  | req q k => q :: asked h a (k (a q))
/-- the calls of that run -/
def called (h : Pt → Val) (a : Rq → Rc) : Adv Pt Val Rq Rc Out → List Pt
  | done _ => []
  | call x k => x :: called h a (k (h x))
  | req q k => called h a (k (a q))
/-- on every branch each request q satisfies P q' q for all earlier q' (l: those made so far) -/
def Always (P : Rq → Rq → Prop) : Adv Pt Val Rq Rc Out → List Rq → Prop
  | done _, _ => True
  | call _ k, l => ∀ y, Always P (k y) l
  | req q k, l => (∀ q' ∈ l, P q' q) ∧ ∀ r, Always P (k r) (q :: l)
end Adv

/-- the record of an earlier request with the same key, if any -/
def look {Rq Rc I : Type} (key : Rq → I) (q : Rq) : List (Rq × Rc) → Option Rc
  | [] => none
  | e :: l => if key e.1 = key q then some e.2 else look key q l

/-- replay repeats; a new key is passed on to O, which sees inp q only -/
def replay {Rq Rc I In σ : Type} (key : Rq → I) (inp : Rq → In) (O : σ → In → Law (Rc × σ))
    (s : σ × List (Rq × Rc)) (q : Rq) : Law (Rc × σ × List (Rq × Rc)) :=
  (look key q s.2).elim ((O s.1 (inp q)).map fun a => (a.1, a.2, (q, a.1) :: s.2))
    fun r => ret (r, s.1, (q, r) :: s.2)

/-- multi-key advantage of B against the family f: one key, or one random function, per index -/
def prf {I Key Fn : Type} [Finite I] [Finite Key] [Nonempty Key] [Finite Fn] [Nonempty Fn]
    (f : Key → Fn) (B : (I → Fn) → Law Bool) : ℝ :=
  adv ((unif (I → Key)).bind fun κ => B fun i => f (κ i)) ((unif (I → Fn)).bind B)

/-- The seeded game on one side.  ω holds the adversary's coins and any public table.
NS, NF: names of hidden seeds and hidden fresh words.  att is a function of input and draws. -/
structure Seeded (Ω Pt Val Rq Rc NS NF Wd In Dg D : Type) where
  μ : Law Ω
  A : Ω → Adv Pt Val Rq Rc Bool
  h : Ω → Pt → Val
  name : Rq → NS ⊕ NF
  o : Rq → Wd
  inp : Rq → In
  dg : Ω → In → Dg
  att : Ω → In → D → Rc

namespace Seeded
variable {Ω Pt Val Rq Rc NS NF Wd In Dg D D₁ Ws Sl : Type}
/-- the triple that defines the pattern -/
def tri (g : Seeded Ω Pt Val Rq Rc NS NF Wd In Dg D) (q : Rq) : (NS ⊕ NF) × Wd × In :=
  (g.name q, g.o q, g.inp q)
/-- the game with draws read from a table at (name, o, digest) -/
def on (g : Seeded Ω Pt Val Rq Rc NS NF Wd In Dg D) (Φ : (NS ⊕ NF) × Wd × Dg → D) : Law Bool :=
  g.μ.map fun ω => (g.A ω).eval (g.h ω) fun q =>
    g.att ω (g.inp q) (Φ (g.name q, g.o q, g.dg ω (g.inp q)))
/-- col: the game with its own uniform draws for each triple has two requests with one
(name, o), different inputs and one digest -/
def col [Finite NS] [Finite NF] [Finite Wd] [Finite In] [Finite D] [Nonempty D]
    (g : Seeded Ω Pt Val Rq Rc NS NF Wd In Dg D) : ℝ :=
  g.μ.E fun ω => (unif ((NS ⊕ NF) × Wd × In → D)).Pr fun F =>
    let l := (g.A ω).asked (g.h ω) fun q => g.att ω (g.inp q) (F (g.tri q))
    ∃ q ∈ l, ∃ q' ∈ l, g.name q = g.name q' ∧ g.o q = g.o q' ∧ g.inp q ≠ g.inp q' ∧
      g.dg ω (g.inp q) = g.dg ω (g.inp q')
/-- true coins for each new triple, replay for repeats -/
def fresh [Finite D] [Nonempty D] (g : Seeded Ω Pt Val Rq Rc NS NF Wd In Dg D) : Law Bool :=
  g.μ.bind fun ω => (g.A ω).play (fun _ => g.h ω)
    (replay g.tri g.inp fun (_ : Unit) i => (unif D).map fun d => (g.att ω i d, ())) ((), [])

variable [Finite NS] [Finite NF] [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite D₁] [Nonempty D₁]
  [Finite Ws] [Nonempty Ws] [Finite Sl] [Nonempty Sl]
  (g : Seeded Ω Pt Val Rq Rc NS NF Wd In Dg (D₁ × Sl))
  (G : Wd → Wd → Dg → D₁ × Ws)     -- G seed fresh digest = (draws, word for the salts)
  (st : Ws → Sl)                   -- the salt stream (leaf: Ws = Sl = Unit)

/-- draws from one function for each name -/
def tab (ΦS : NS → Wd × Dg → D₁ × Ws) (ΦF : NF → Wd × Dg → D₁ × Ws) (i : (NS ⊕ NF) × Wd × Dg) :
    D₁ × Sl := let y := Sum.elim ΦS ΦF i.1 i.2; (y.1, st y.2)
def keyS (k : Wd) (x : Wd × Dg) := G k x.1 x.2
def keyF (k : Wd) (x : Wd × Dg) := G x.1 k x.2
/-- the real game: hidden words uniform -/
def real : Law Bool := (unif (NS → Wd)).bind fun κ => (unif (NF → Wd)).bind fun κ' =>
  g.on (tab st (fun n => keyS G (κ n)) fun n => keyF G (κ' n))
/-- the sum of three advantages; each reduction runs the game once -/
def prfs : ℝ :=
  prf (keyS G) (fun ΦS => (unif (NF → Wd)).bind fun κ' => g.on (tab st ΦS fun n => keyF G (κ' n)))
  + prf (keyF G) (fun ΦF => (unif (NS → Wd × Dg → D₁ × Ws)).bind fun ΦS => g.on (tab st ΦS ΦF))
  + prf st (fun Ψ => (unif ((NS ⊕ NF) × Wd × Dg → D₁)).bind fun Φ => g.on fun i => (Φ i, Ψ i))
end Seeded
end MaskedHiding
