import ShieldedLedger.GhostSetUnread
import ShieldedLedger.ValidatorView
/-! Instances at full depth, and two limits of the ledger theorems. -/
namespace ShieldedLedgerModel
open Tm SanityChains
/-- the one-cell payment, the 3-of-5 run and the spend of a change note under a note tree of depth 45 -/
theorem deep : (play {} { env l1 with depth := 45 } {} (funding ++ [p1.at 0])).any (fun s => sound s && spent v1 s) = true ∧
    (play {} { env l2 with depth := 45 } {} (funding ++ [p2.at 0])).any (fun s => sound s && spent q1 s) = true ∧
    (play {} { env lClaim with depth := 45 } {} (funding ++ [p1.at 0] ++ wait 16 ++ [pClaim.at 16])).any
      (fun s => sound s && spent c1 s) = true := by decide +kernel
/-- solvency and no_inflation also hold on a chain whose pool exceeds all issuance: the transparent counter is then negative.
    total_supply is the statement that excludes it. -/
def pAir : Plan := { xin := 1000000, acts := [ac (dummy A 1) 1000000 A r01 true sigA, ac (dummy A 2) 0 A r01 false none] }
theorem pool_above_issue : Holds {} [] (funding ++ [pAir.at 0]) fun s => sound s && decide (s.issued < s.pool ∧ s.ext < 0) := by
  decide +kernel
/-- XIn is decidable, by cases on the event. Below, supply_play shows that the hypothesis of total_supply holds along a chain with two payments and an update item, and refuses the payment above -/
instance (s e) : Decidable (XIn s e) := by cases e <;> unfold XIn <;> infer_instance
def xplay (P : Params) (E : Env) : Led × QS → QScript → Option (Led × QS)
  | s, [] => some s
  | s, f :: l => if CoreOK rulesQT E s.1 (f s.1).e ∧ XIn s.1 (f s.1).e then
      (qstep P E s.1 s.2 (f s.1)).bind fun q => xplay P E (apply {} E s.1 (f s.1).e, q) l else none
theorem xplay_reach {P E} : ∀ (l : QScript) {s s'}, XReach P E s → xplay P E s l = some s' → XReach P E s'
  | [], _, _, h, hr => by cases hr; exact h
  | f :: l, _, _, h, hr => by
    unfold xplay at hr; split at hr
    · rename_i c; obtain ⟨q, h1, h2⟩ := Option.bind_eq_some_iff.1 hr
      exact xplay_reach l (.step _ h c.1 c.2 h1) h2
    · cases hr
/-- at chi = 0 updates are unpaid: a block takes nothing out of the burn -/
theorem unpaid {P E s q q' m x l b cl evs its} (h0 : E.chi = 0) (h : qstep P E s q ⟨.close m x l b cl, evs, its⟩ = some q') : cl = 0 := by
  simp only [qstep, updateReward, h0, Nat.zero_mul, Nat.zero_min] at h
  split at h
  · assumption
  · cases h
def envU : Env := { env lq with chi := 0 }
/-- the chain pre with an unpaid item -/
def preU (k : Nat) : QScript := lift funding ++ [qtx p1 0 [evZ 0, evZ 0]] ++
  [fun s => { e := close [] 8 0 {} s, its := [it2] }] ++ lift (wait (k + 1))
theorem supply_play : (∃ s, XReach PQ envU s ∧ s.1.filed.length = 4 ∧ 0 < s.1.pool ∧ s.1.burnt = 8 ∧ (s.2.sh []).base = 2) ∧
    xplay PQ (env []) ({}, QS.init) (lift funding ++ [qtx pAir 0 [evZ 0, evZ 0]]) = none ∧
    (qplay PQ (env []) ({}, QS.init) (lift funding ++ [qtx pAir 0 [evZ 0, evZ 0]])).isSome = true := by
  have : (xplay PQ envU ({}, QS.init) (preU 62 ++ [qtx (pw 64) 64 [evR 64, evN 64]])).any
      (fun s => decide (s.1.filed.length = 4 ∧ 0 < s.1.pool ∧ s.1.burnt = 8 ∧ (s.2.sh []).base = 2)) = true := by decide +kernel
  obtain ⟨s, a, b⟩ := (Option.any_eq_true _ _).1 this
  exact ⟨⟨s, xplay_reach _ .init a, of_decide_eq_true b⟩, Option.isNone_iff_eq_none.1 (by decide +kernel), by decide +kernel⟩
/-- the hypotheses of wire_step hold for a spend after pruning -/
theorem wire_play : ∃ s w rt, QReach PQ envU s ∧ s.1.filed ≠ [] ∧ WireOK PQ envU s.1.ctx s.2 w rt := by
  have : (qplay PQ envU ({}, QS.init) (preU 62)).any
      (fun s => decide (s.1.filed ≠ [] ∧ StepOK {} envU s.1 ((pw 64).at 64 {} s.1))) = true := by decide +kernel
  obtain ⟨s, a, b⟩ := (Option.any_eq_true _ _).1 this
  have r : QReach PQ envU s := qplay_steps _ (.refl _) a
  obtain ⟨rt, h⟩ := wire_step_complete z PQ_ok.1 PQ_ok.2.1 PQ_ok.2.2 r (of_decide_eq_true b).2
  exact ⟨s, _, rt, r, (of_decide_eq_true b).1, h⟩
/-- Acct holds, for any Env, with a log that holds every message that verifies: the theorems on authority say nothing about when, or whether, an entry was made before the spend -/
def anyAcct (E : Env) : Acct E := ⟨0, 1, [a 0], a, [], fun k m => E.Vf 0 k m = true, by decide, fun _ _ _ _ h => h⟩
end ShieldedLedgerModel
