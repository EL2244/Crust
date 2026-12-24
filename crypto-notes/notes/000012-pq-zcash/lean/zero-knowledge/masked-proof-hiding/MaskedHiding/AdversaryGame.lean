import Reproof.Law
/-! Classical adversaries with calls to a table and requests to a prover.  DEFINITIONS ONLY.
An adversary is a tree (its coins are fixed; bounds survive averaging over them). -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

inductive Adv (Pt Val Rq Rc Out : Type) : Type
  | done (o : Out) : Adv Pt Val Rq Rc Out
  | call (x : Pt) (k : Val → Adv Pt Val Rq Rc Out) : Adv Pt Val Rq Rc Out
  | req (q : Rq) (k : Rc → Adv Pt Val Rq Rc Out) : Adv Pt Val Rq Rc Out

namespace Adv
variable {Pt Val Rq Rc Out σ : Type}

/-- play against a state σ: calls read `rd`, requests are answered by `O`, which may change the state -/
def playS (rd : σ → Pt → Val) (O : σ → Rq → Law (Rc × σ)) : Adv Pt Val Rq Rc Out → σ → Law (Out × σ)
  | done o, s => ret (o, s)
  | call x k, s => playS rd O (k (rd s x)) s
  | req q k, s => (O s q).bind fun a => playS rd O (k a.1) a.2

/-- the output alone -/
def play (rd : σ → Pt → Val) (O : σ → Rq → Law (Rc × σ)) (A : Adv Pt Val Rq Rc Out) (s : σ) : Law Out :=
  (A.playS rd O s).map Prod.fst

/-- at most c calls on every branch -/
def Calls : Adv Pt Val Rq Rc Out → ℕ → Prop
  | done _, _ => True
  | call _ k, c => 0 < c ∧ ∀ y, Calls (k y) (c - 1)
  | req _ k, c => ∀ r, Calls (k r) c

/-- at most n requests on every branch -/
def Reqs : Adv Pt Val Rq Rc Out → ℕ → Prop
  | done _, _ => True
  | call _ k, n => ∀ y, Reqs (k y) n
  | req _ k, n => 0 < n ∧ ∀ r, Reqs (k r) (n - 1)

/-- with c calls made so far, at most C calls are made before any request -/
def Early (C : ℕ) : Adv Pt Val Rq Rc Out → ℕ → Prop
  | done _, _ => True
  | call _ k, c => ∀ y, Early C (k y) (c + 1)
  | req _ k, c => c ≤ C ∧ ∀ r, Early C (k r) c
end Adv
end MaskedHiding
