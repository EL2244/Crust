import Ledger.Claims
/-! The claims without V1, V4, V7 and V8, with the same statements, over this premise. -/
namespace PrunedLedger.RingOnly
variable (P : Params) (H : Hash Nat) (S : Scheme Nat)
/-- True holds the places of V1 and V4 -/
def V (x : Inst) (w : Wit) : Prop := True ∧ V2 H x w ∧ V3 P H x w ∧ True ∧ V5 P H x w ∧ V6 H x w
abbrev Ring (an : Nat) (Y : WForm) : Prop := N1 P Y.toForm ∧ ∀ j < Y.eff.c, RingOnly.V P H (Y.inst P an j) (Y.v j)
def ApprovalNeedsOwner (an : Nat) (Y : WForm) (runs : List (Run Nat)) (avk β : Nat) (N : Full Nat) (f f' j : Nat) :
    Prop := Ring P H an Y → Y.WitS P H S → (∀ R ∈ runs, R.Ok P H) → NoForgery H S runs avk Y →
  j < Y.eff.c → ((N.Of H avk β ∧ ∃ N' ∈ (Y.v j).ins,
      N'.pk H = N.pk H ∨ N'.cm H = N.cm H ∨ N'.nf H f' = N.nf H f) ∨
    ∃ R ∈ runs, R.avk = avk ∧ ∃ c ∈ R.cells, (R.opening P H c).desc H = Y.eff.a j) →
  ∃ R ∈ runs, R.avk = avk ∧ R.eff = Y.eff ∧ R.lo ≤ j ∧ j < R.hi
def ApprovalTruthObeys (an : Nat) (Y : WForm) (R : Run Nat) : Prop :=
  Ring P H an Y → On P H R Y → Truth H R Y ∧ Obeys P H R Y
def ApprovalRunsDisjoint (an : Nat) (Y : WForm) (R R' : Run Nat) : Prop := Ring P H an Y → On P H R Y → On P H R' Y →
  (R.hi ≤ R'.lo ∨ R'.hi ≤ R.lo ∨ (R.lo = R'.lo ∧ R.hi = R'.hi ∧ R.avk = R'.avk)) ∧
  R.net = ((List.range' R.lo (R.hi - R.lo)).map Y.net).sum ∧ (R.lastFee.isSome ↔ R.hi = Y.eff.c)
def ApprovalUncoveredNet (an : Nat) (Y : WForm) (Rs : List (Run Nat)) : Prop := Ring P H an Y → Rs ≠ [] →
  (∀ R ∈ Rs, On P H R Y) → (if Y.eff.id ≠ 0 ∨ ∃ R ∈ Rs, R.hi = Y.eff.c then 0 else Y.eff.vb) ≤
    (((List.range Y.eff.c).filter fun j => ∀ R ∈ Rs, ¬ (R.lo ≤ j ∧ j < R.hi)).map Y.net).sum
def ApprovalTxBinding (an an' : Nat) (X Y : WForm) : Prop := Ring P H an X → Ring P H an' Y →
  X.eff.tx H = Y.eff.tx H → X.eff = Y.eff ∧ X.acts = Y.acts ∧ X.ins = Y.ins ∧ X.outs H = Y.outs H ∧
  (∀ (i : Nat) a, X.acts[i]? = some a → ¬ a.isSpend → X.pairs[i]? = Y.pairs[i]?) ∧
  (X.last.κs = Y.last.κs ∧ X.last.w = Y.last.w ∧ X.last.cap = Y.last.cap) ∧
  ∀ j < X.eff.c, (X.v j).eb = (Y.v j).eb
end PrunedLedger.RingOnly
