import MaskedHiding.QuantumRealIdealDefs
/-! Oracles with backward queries for Real and Ideal on true coins.  DEFINITIONS ONLY. -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

/-- forward points, and backward points v that return the least preimage (none if there is none; a fixed
function of v can be put in by the adversary) -/
def ext {Pt Val : Type} [LinearOrder Pt] (H : Pt → Val) : Pt ⊕ Val → Val ⊕ Option Pt
  | .inl p => .inl (H p)
  | .inr v => .inr (first fun p => H p = v)

variable {Val Nn Sn St Wd Rc X P0 B : Type} [LinearOrder Nn] [LinearOrder (Pts P0 St Wd Sn Nn)]
/-- Sim: forward H'; backward at a written value its point, else as H does -/
def rdI (H : Pts P0 St Wd Sn Nn → Val) (L : St × Wd × Sn → Option (Nn × Val)) :
    Pts P0 St Wd Sn Nn ⊕ Val → Val ⊕ Option (Pts P0 St Wd Sn Nn)
  | .inl p => .inl (rdH H L p)
  | .inr v => if h : ∃ a : (St × Wd × Sn) × Nn, L a.1 = some (a.2, v) then .inr (some (.inr h.choose))
      else ext H (.inr v)

end MaskedHiding
