import MaskedHiding.QuantumSeededLeafDefs
import MaskedHiding.CompiledProverDefs
/-! The seeded setting for quantum adversaries; the compiled prover on given draws. -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

def QAdv.Always {B Pt Val Rq Rc Out : Type} [Fintype B] (P : Rq → Rq → Prop) :
    QAdv B Pt Val Rq Rc Out → List Rq → Prop
  | .done _, _ => True
  | .call _ k, l => ∀ y, Always P (k y) l
  | .req q k, l => (∀ q' ∈ l, P q' q) ∧ ∀ r, Always P (k r) (q :: l)
  | .query _ k, l => Always P k l
  | .meas _ _ _ k, l => ∀ i, Always P (k i) l

/-- as prf; B gives the chance of output 1 -/
def prfQ {I Key Fn : Type} [Finite I] [Finite Key] [Nonempty Key] [Finite Fn] [Nonempty Fn]
    (f : Key → Fn) (B : (I → Fn) → ℝ) : ℝ :=
  |((unif (I → Key)).E fun κ => B fun i => f (κ i)) - (unif (I → Fn)).E B|

/-- as Seeded, with a quantum adversary; all worlds are chances of output 1 -/
structure QSeeded (B Ω Pt Val Rq Rc NS NF Wd In Dg D : Type) [Fintype B] where
  μ : Law Ω
  A : QAdv B Pt Val Rq Rc Bool
  ψ : Vec B
  h : Ω → Pt → Val
  name : Rq → NS ⊕ NF
  o : Rq → Wd
  inp : Rq → In
  dg : Ω → In → Dg
  att : Ω → In → D → Rc

namespace QSeeded
open Seeded
variable {B Ω Pt Val Rq Rc NS NF Wd In Dg D₁ Ws Sl : Type} [Fintype B] [Finite NS] [Finite NF]
  [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite In] [Finite D₁] [Nonempty D₁] [Finite Ws] [Nonempty Ws]
  [Finite Sl] [Nonempty Sl] (g : QSeeded B Ω Pt Val Rq Rc NS NF Wd In Dg (D₁ × Sl))
  (G : Wd → Wd → Dg → D₁ × Ws) (st : Ws → Sl)
def tri (q : Rq) : (NS ⊕ NF) × Wd × In := (g.name q, g.o q, g.inp q)
def on (Φ : (NS ⊕ NF) × Wd × Dg → D₁ × Sl) : ℝ :=
  g.μ.E fun ω => g.A.win (fun _ : Unit => g.h ω)
    (fun _ q => ret (g.att ω (g.inp q) (Φ (g.name q, g.o q, g.dg ω (g.inp q))), ())) () g.ψ
def col : ℝ := g.μ.E fun ω => (unif ((NS ⊕ NF) × Wd × In → D₁ × Sl)).E fun F =>
  g.A.val (fun _ => g.h ω) (fun l _ => l) (fun l q => ret (g.att ω (g.inp q) (F (g.tri q)), q :: l))
    (fun _ l => if ∃ q ∈ l, ∃ q' ∈ l, g.name q = g.name q' ∧ g.o q = g.o q' ∧ g.inp q ≠ g.inp q' ∧
      g.dg ω (g.inp q) = g.dg ω (g.inp q') then 1 else 0) [] g.ψ
def fresh : ℝ := g.μ.E fun ω => g.A.win (fun _ => g.h ω)
  (replay g.tri g.inp fun (_ : Unit) i => (unif _).map fun d => (g.att ω i d, ())) ((), []) g.ψ
def real : ℝ := (unif (NS → Wd)).E fun κ => (unif (NF → Wd)).E fun κ' =>
  g.on (tab st (fun n => keyS G (κ n)) fun n => keyF G (κ' n))
def prfs : ℝ :=
  prfQ (keyS G) (fun ΦS => (unif (NF → Wd)).E fun κ' => g.on (tab st ΦS fun n => keyF G (κ' n)))
  + prfQ (keyF G) (fun ΦF => (unif (NS → Wd × Dg → D₁ × Ws)).E fun ΦS => g.on (tab st ΦS ΦF))
  + prfQ st (fun Ψ => (unif ((NS ⊕ NF) × Wd × Dg → D₁)).E fun Φ => g.on fun i => (Φ i, Ψ i))
end QSeeded

variable {X P0 Val Nn Sn St Wd Rc D : Type} [LinearOrder Nn] {W Ω Msg J A V Z : X → Type}
  [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)]
  (I : ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
  (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc)
  (cut : ∀ x, D → (V x →+ A x) × Ω x × (J x → V x))

/-- uniform draws are cut into key, masks and salts of the right laws -/
def Cut [Finite D] [Nonempty D] : Prop := ∀ x w, (I x).R w → (unif D).map (cut x) =
  (I x).key.bind fun T => ((I x).P w).mask.bind fun ω => (Law.pi fun _ => (I x).salt).map fun s => (T, ω, s)

/-- the compiled prover on the draws d -/
def seedAtt (H : Pts P0 St Wd Sn Nn → Val) (q : Rq I) (d : D) : Rc :=
  (det (I q.1) (K (fun p => H (.inl p)) q.1) ((I q.1).P q.2.1)
    (fun t as x => (t, (I q.1).search as fun ν => H (.inr (x, ν)))) () (cut q.1 d).1 (cut q.1 d).2.1
    (cut q.1 d).2.2).1
end MaskedHiding
