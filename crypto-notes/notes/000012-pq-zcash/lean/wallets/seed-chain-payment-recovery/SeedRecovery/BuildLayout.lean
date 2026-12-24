import SeedRecovery.WalletDefinition
import LedgerRules.LiveMake
/-! Build: the host lays out the places; notes are set after rho, the memo after the cell words. -/
namespace LedgerRules.ChainCircuits.SeedWallet
inductive Sl (W γ : Type) | inp (j : Nat) (n : Note W) | pay (y : Pay W γ) (v : U) | void
/-- w: value of the fee note; ck: plan key; tau: a random word, or H_fl(random word, X); lane: the digest of the transparent part, or the word that binds the anchor under the pin rule -/
structure Ask (W β γ : Type) where
  cells : List (List (Sl W γ))
  (vbal till w cap : U)
  coin : Nat
  (lane ck tau z X : W)
  b : β
variable {W β γ : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth) (X : Ver W) (B : Bs W β γ)
def Sl.payOf : Sl W γ → Option (Pay W γ × U) | .pay y v => some (y, v) | _ => none
def Sl.inOf : Sl W γ → Option (Nat × Note W) | .inp j n => some (j, n) | _ => none
def Sl.net : Sl W γ → Int | .inp _ n => n.v.toNat | .pay _ v => -(v.toNat : Int) | .void => 0
namespace Ask
variable (r : Ask W β γ) (au vr : W)
def ins : List (Nat × Note W) := r.cells.flatten.filterMap Sl.inOf
def hd : Hd W := ⟨.ofNat r.cells.flatten.length, [], r.vbal, P.branch, r.till, r.coin, r.lane, []⟩
def gr : W := if r.coin = 0 then (r.ins.head?.map (·.2.cm o)).getD (zero o) else (r.hd P).u o
def rho : W := o.H DomainTagNumber.r [r.tau, r.gr o P]
def psi (i : Nat) : W := o.H DomainTagNumber.pad [r.rho o P, ChainCircuits.coin o r.ck (4 * i + 2)]
def note (y : (Pay W γ × U) × Nat) : Note W := let f := Ver.Pay.face o X vr (r.psi o P y.2) y.1.1
  X.note o f.1 (X.fp o f.1 f.2.1) f.2.2.1 (r.psi o P y.2) y.1.2 (X.ht o f.2.2.2)
def raw (a : Sl W γ × Nat) : Raw W := let co := ChainCircuits.coin o r.ck; let out n : Raw W := (⟨false, n, co (4 * a.2 + 1), none⟩, co (4 * a.2 + 3), co (4 * a.2 + 2), 0, false)
  match a.1 with
  | .inp j n => (⟨true, n, co (4 * a.2 + 4), none⟩, (pakV o au vr j).bl, zero o, j, r.coin == 0 && n.cm o == r.gr o P)
  | .pay y v => out (r.note o P X vr ((y, v), a.2))
  | .void => out ⟨zero o, r.psi o P a.2, co (4 * a.2 + 4), 0⟩
def draft : Draft W := let n := X.feeN o P au vr r.z (zero o) r.w
  ⟨r.hd P, r.cells.flatten.zipIdx.map fun a => some (r.raw o P X au vr a), r.ck, au, r.tau, r.gr o P, r.rho o P, n.pk, r.w, r.cap, 0 - 1, some n.rcm⟩
def ev : Evd W β γ := ⟨r.X, r.z, r.b, r.cells.map fun c => (c.filterMap Sl.payOf).head?.map (·.1)⟩
def build (low : W → U) : Option (Plan W) := do
  let p ← (r.draft o P X au vr).close o P Au low (List.range r.cells.flatten.length)
  let n ← p.q.chg o P
  let es ← (p.q.cells.zip r.ev.ys).zipIdx.mapM (X.cellE o P Hs B au vr p.q r.X)
  pure (p.withMemo (X.put o (X.rcd o (X.chg o vr) n.psi [putV o n.v, r.z]) (es.map (·.1))))
/-- the lines asked: cell, pk, hr, text, value, type -/
def asked : List (Nat × W × W × List W × U × Bool) := (List.range r.cells.length).flatMap fun k => ((r.cells.getD k []).filterMap Sl.payOf).map fun y =>
  let f := Ver.Pay.face o X vr (zero o) y.1; (k, f.1, f.2.1, f.2.2.2, y.2, y.1.isFat)
end Ask
def Line.view (a : Line W) : Nat × W × W × List W × U × Bool := (a.r, a.nt.pk, a.hr, a.text, a.nt.v, a.fat)
end LedgerRules.ChainCircuits.SeedWallet
