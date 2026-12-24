import NodeHiding.SendingOrderSampler
import NodeHiding.NodeToyFamily
import Reproof.Expectations
/-! The law 𝒟, written out. -/
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F) (P : Circ F)
local notation "ι" => algebraMap K F

/-- The ideal record: uniform κ, digests from their mean law, the messages of the provers Q under the
strategy, each opened salt uniform among those that give its digest (uniform if none fits). -/
def ideal {X W Ω Ω' Msg C J Z : Type} [Finite K] [Fintype J] {a e : ℕ} (I : IOP X W Ω Msg C J (Fin a → K))
    (h : Hsh X Msg C J K Z a e) (ν : Law Ω') (Q : Ω' → List C → Msg) (x : X) : Law (PRec Msg C J K Z a e) :=
  (unif _).bind fun κ => (pi fun t => meanLaw (unif _) fun p => h.H t p.2 p.1).bind fun dg =>
    (ν.map fun r => run (Q r) (h.Γ x κ dg) I.n).bind fun v =>
      (pi fun t => if I.opened x v.1 v.2.tail t then
        ((unif _).cond (fun s => h.H t s (I.ans x v.1 v.2.tail t + hankel κ s)) (dg t)).map some else ret none).map
        fun so => (κ, dg, v, so)

variable [Finite K] [Finite F] {Id Rt Pf Dt Z As : Type} {e : ℕ}
/-- 𝒟°(x), from the sampler, for all x -/
def lawX (h : Hsh (Fin 8 → K) (Option (Vw K F)) (Coin F) (Fin n0) K Z 55 e) (x : Fin 8 → K) :=
  ideal (iop S P) h (unif (Core K F × F)) (fun q cs => if InCut S cs then some (simP S P x q cs) else none) x
/-- 𝒟: a uniform point (0 without slots), its true value, then 𝒟°(x) -/
def NodeFormat.law (N : NodeFormat K F Id Rt Pf Dt Z As e) (st : Id × Rt) :=
  (if N.R.slots st.1 = [] then ret 0 else (unif (Fin (N.R.n st.1) → F)).map nat).bind fun p =>
  (lawX S (N.circ st.1) (N.h st.1) (N.R.hdr st.1 st.2 (N.R.acc st.1 p))).map fun r => (N.R.acc st.1 p, r)
end NodeHiding
