import MaskedHiding.CompiledProverDefs
/-! Algorithms on H with their calls, the verifier's chain, Sim with a log. -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

/-- F is a randomised algorithm with at most c calls to H; it returns its output and its calls -/
inductive OAlg {Pt Val α : Type} : ℕ → ((Pt → Val) → Law (α × List Pt)) → Prop
  | done (c : ℕ) (a : α) : OAlg c fun _ => ret (a, [])
  | call (c : ℕ) (x : Pt) (k : Val → (Pt → Val) → Law (α × List Pt)) : (∀ y, OAlg c (k y)) →
      OAlg (c + 1) fun H => (k (H x) H).map fun r => (r.1, x :: r.2)
  | coin (c : ℕ) {β : Type} (μ : Law β) (k : β → (Pt → Val) → Law (α × List Pt)) : (∀ b, OAlg c (k b)) →
      OAlg c fun H => μ.bind fun b => k b H

/-- F computes the law f with at most c calls -/
def Computes {Pt Val α : Type} (c : ℕ) (F : (Pt → Val) → Law (α × List Pt)) (f : (Pt → Val) → Law α) :
    Prop := OAlg c F ∧ ∀ H, (F H).map Prod.fst = f H

/-- a straight-line extractor (it reads the output and the calls with their answers) errs with chance
at most ε against all algorithms with Q calls to the unprogrammed H -/
def KS {Pt Val Out : Type} [Finite Pt] [Finite Val] [Nonempty Val] (Acc : (Pt → Val) → Out → Prop)
    (Fail : Out → List (Pt × Val) → Prop) (Q : ℕ) (ε : ℝ) : Prop :=
  ∀ F, OAlg Q F → ((unif (Pt → Val)).E fun H =>
    (F H).Pr fun r => Acc H r.1 ∧ Fail r.1 (r.2.map fun p => (p, H p))) ≤ ε

/-- the verifier, for one table off the transcript calls, one (format, statement) and one proof -/
structure Ver (Val Nn Wd : Type) where
  words : List Val → Wd
  nonce : ℕ → Nn
  acc : List Val → Prop

variable {X P0 Pf Id Val Nn Sn St Wd Rc : Type} [LinearOrder Nn] {W Ω Msg J A V Z : X → Type}
  [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)]
  (I : ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
  (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc)
  (Vf : (P0 → Val) → X → Pf → Ver Val Nn Wd)

/-- the verifier's call after the answers as -/
def vpt (H₀ : P0 → Val) (o : X × Pf) (as : List Val) : (St × Wd × Sn) × Nn :=
  ((as.head?.elim (K H₀ o.1).init (I o.1).nxt, (Vf H₀ o.1 o.2).words as, (I o.1).num as.length),
    (Vf H₀ o.1 o.2).nonce as.length)
/-- its first j answers under the table H -/
def vans (H : Pts P0 St Wd Sn Nn → Val) (o : X × Pf) : ℕ → List Val
  | 0 => []
  | j + 1 => H (.inr (vpt I K Vf (fun p => H (.inl p)) o (vans H o j))) :: vans H o j
def Acc (H : Pts P0 St Wd Sn Nn → Val) (o : X × Pf) : Prop :=
  (Vf (fun p => H (.inl p)) o.1 o.2).acc (vans I K Vf H o (I o.1).n)

/-- writes, simulated statements, transcript calls at the nonces taken -/
abbrev Log (X Val Nn Sn St Wd : Type) :=
  ((St × Wd × Sn → Option (Nn × Val)) × List ((St × Wd × Sn) × Nn)) × List X

/-- the simulator, which also logs -/
def simL [Finite Val] (H : Pts P0 St Wd Sn Nn → Val) (s : Log X Val Nn Sn St Wd) (x : X) :
    Law (Rc × Log X Val Nn Sn St Wd) :=
  (I x).star.bind fun y => (attempt (I x) (K (fun p => H (.inl p)) x) ((I x).Ps y) (fun t as p =>
    let r := (I x).simG y t.1 as p fun ν => H (.inr (p, ν))
    ((r.1, (r.2.map fun a => (p, a.1)).toList ++ t.2), r.2)) s.1).map fun a => (a.1, a.2, x :: s.2)

/-- Chains: one state map, step numbers that count, and a first call that fixes ι of
(format, statement).  Leaf: ι is the identity.  Top: ι is the hash that starts the chain. -/
structure Chains (nxt : Val → St) (ι : (P0 → Val) → X → Id) (fst : (P0 → Val) → X → Wd → Prop) : Prop where
  nxt : ∀ x, (I x).nxt = nxt
  num : ∀ x x', ∀ i < (I x).n, ∀ j < (I x').n, (I x).num i = (I x').num j → i = j
  prv : ∀ H₀ x T d m o, fst H₀ x ((K H₀ x).ab T d [m] o)
  ver : ∀ H₀ x π, fst H₀ x ((Vf H₀ x π).words [])
  start : ∀ H₀ x x' w, (K H₀ x).init = (K H₀ x').init → fst H₀ x w → fst H₀ x' w → ι H₀ x = ι H₀ x'

/-- two calls of Sim and verifier collide: transcript calls on the next state, or starts on ι -/
def Col (nxt : Val → St) (ι : (P0 → Val) → X → Id) (H : Pts P0 St Wd Sn Nn → Val) (o : X × Pf)
    (s : Log X Val Nn Sn St Wd) : Prop :=
  let Q := fun p => p ∈ s.1.2 ∨ ∃ j < (I o.1).n, p = vpt I K Vf (fun p => H (.inl p)) o (vans I K Vf H o j)
  (∃ p p', Q p ∧ Q p' ∧ p ≠ p' ∧ nxt (H (.inr p)) = nxt (H (.inr p'))) ∨
  ∃ x ∈ o.1 :: s.2, ∃ x' ∈ o.1 :: s.2, x ≠ x' ∧ ι (fun p => H (.inl p)) x = ι (fun p => H (.inl p)) x'
end MaskedHiding
