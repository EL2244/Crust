import WalkPrivacy.WitnessDefs
/-! For stray_forms: the list of calls.  Nothing here reads E.sk. -/
namespace WalkPrivacy
open PrunedLedger
variable {U : ℕ} (P : Params) (E : Env U ℕ) (h : Hon U ℕ) (R : Rec U)
/-- the form of a plan at an epoch and fee, with its witnesses of V2 to V6 -/
def pf (e : Entry U ℕ) (ep fee : ℕ) : WForm :=
  { eff := e.eff P E, ℓ := 0, e := ep, pairs := e.pairs P E ep, fee := fee
    cms := ((e.change P E fee).tri E.H).cm E.H, vw := (e.plan P E).cells.map fun c => ⟨c, 0, 0, []⟩, sw := [] }
/-- one form for each plan, and the forms released -/
def planForms : List WForm :=
  h.plans.map (pf P E · 0 0) ++ R.rels.filterMap fun r => h.plans[r.1]?.map (pf P E · r.2.e r.2.fee)
/-- ak of the inputs; rcm of change and outputs -/
def keyCalls (e : Entry U ℕ) : List Call := let K := E.K e.a
  e.q.ins.map (fun x => (.ak, [K.avk, K.β x.1])) ++ (.co, coinArgs K e.q e.z 7 2) ::
    (List.range e.q.outs.length).map fun i => (.co, coinArgs K e.q e.z 3 (e.q.ins.length + i))
def pkCalls : Sy U → List Call
  | .pk a k => [(.pk, [E.H .ak [(E.K a).avk, (E.K a).β k], E.H .nk [(E.K a).nk k]])] | _ => []
/-- the calls of W, of the devices, of the plans' forms, and of the wallets -/
def calls (s : Bool) (W : WForm) : List Call :=
  W.calls P E.H ++ ((signed P E h R).flatMap (·.calls P E.H) ++ ((planForms P E h R).flatMap (·.callsV P E.H) ++
  (h.plans.flatMap (keyCalls E) ++
  (R.lists.flatMap (fun l => (E.K (l.1 s).1).calls E.H (l.1 s).2.1 ((l.1 s).2.2.get P E h) [l.2]) ++
  R.pks.flatMap fun x => pkCalls E (x.1 s)))))
end WalkPrivacy
