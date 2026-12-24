import WalkPrivacy.GameDefs
import Ledger.Claims
/-! For stray_forms: witnesses, the log of the devices, states that a run reaches. Definitions. -/
namespace WalkPrivacy
open PrunedLedger
variable {U : ℕ} (P : Params) (S : Scheme ℕ)
/-- V2 to V6 (no anchor, path or read) -/
def VCell (H : Hash ℕ) (x : Inst) (w : Wit) : Prop := V2 H x w ∧ V3 P H x w ∧ V4 H x w ∧ V5 P H x w ∧ V6 H x w
/-- witnesses of V2 to V6 and of S for every cell -/
def Wits (H : Hash ℕ) (W : WForm) : Prop := (∀ j < W.eff.c, VCell P H (W.inst P 0 j) (W.v j)) ∧ W.WitS P H S
/-- what the devices signed: the plans released -/
def signed (E : Env U ℕ) (h : Hon U ℕ) (R : Rec U) : List (Run ℕ) :=
  R.rels.filterMap fun r => h.plans[r.1]?.map fun e => (e.plan P E).run
/-- record and wallets after pairs that count -/
inductive Reach (s : Bool) (E : Env U ℕ) : Rec U → Hon U ℕ → Prop
  | init : Reach s E (.init (·.tx E.H)) ⟨[], [], []⟩
  | step {R h} (B cm m) : Reach s E R h → Counts P R B cm m →
      Reach s E (R.after m (moveR P S E h B (m.move s)).1) (moveR P S E h B (m.move s)).2.1
end WalkPrivacy
