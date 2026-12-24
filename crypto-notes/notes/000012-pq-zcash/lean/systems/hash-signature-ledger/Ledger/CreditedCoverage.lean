import Ledger.Claims
/-! The pool covers credited notes without N3, N6 and V4. -/
namespace PrunedLedger
variable (P : Params) (H : Hash Nat)
/-- V without V4 -/
def Vw (x : Inst) (w : Wit) : Prop :=
  V1 H x w ∧ V2 H x w ∧ V3 P H x w ∧ V5 P H x w ∧ V6 H x w ∧ V7 P H w ∧ V8 P H x w
def CoversWeak (ch : WChain) (Ns : List (Full Nat)) : Prop :=
  (∀ x ∈ forms ch, N1 P x.2.toForm ∧ N2 P x.1 x.2.toForm ∧ ∀ j < x.2.eff.c,
    Vw P H (x.2.inst P (anchor P H (ch.pub.take x.2.ℓ)) j) (x.2.v j)) → N4 P ch.pub → Covers P H ch.pub Ns
end PrunedLedger
