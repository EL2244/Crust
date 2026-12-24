import WalkPrivacy.ToyLedgerRuns
import WalkPrivacy.OpenedRemixDefs
/-! Remixes from opened and listed words; a halt on one side only; the rule on transparent inputs. -/
noncomputable section
namespace WalkPrivacy.WalkResults
open PrunedLedger WalkPrivacy World
/-- the rule on transparent inputs asks nothing if no plan names a transparent input -/
theorem transparent_rule_empty {U} (R : Rec U) (h : ∀ x ∈ R.plans, ∀ t, (x t).2.1.id = 0) (B Y) :
    R.Admits B Y ↔ (Y.pairs = [] → ∃ i ∈ B.v, i.prev = Y.cms) := and_iff_left fun x m t n => absurd (h x m t) n

variable {Q : ℕ} {Tau Td Ξ St In X Str Os D₁ D₂ Pt Rc Ob : Type}
  (w : World 2 Q Tau Td Ξ Unit St In X Str Os D₁ D₂ Pt Rc Ob) (τ : Tau) (ξ : Ξ) (a : Rq Q St X Str Os → List Rc × Option Ob)
  (hc : ∀ m, w.chk τ m ()) (hQ : 6 ≤ Q)
include hc hQ
/-- Whoever knows the change moves the fee; a listed nullifier moves the epoch; wrong words are stray.  The same words
at another epoch pass where the plan spends nothing and are stray where it spends. -/
theorem remix_opened_runs (s) : let e := ends w τ ξ a (stray ToySizeRuns.P) s
    e (raised 8) = some true ∧ e (raised 7) = none ∧
    e (later sweepBoth fun Y nf => Y.pairs.map fun p => (p.2, nf)) = some true ∧
    e (later sweepBoth fun Y _ => Y.pairs.map fun p => (p.2, 12)) = none ∧
    e (later mixed fun Y _ => Y.pairs) = if s then none else some true := by
  have k : ∀ A v, Moves A 6 → toyRun (above ToySizeRuns.P) s A = v ∧ toyRun (under ToySizeRuns.P) s A = v →
      ends w τ ξ a (stray ToySizeRuns.P) s A = v := fun A v m ⟨r, r'⟩ => by
    rw [toyRun, ← run_lift _ _ w hc (ξ := ξ) (a := a) _ A 6 0 _ _ _ m (by omega)] at r r'
    rw [ends, byte_eval]
    rcases w.run_mono _ _ (le_over ToySizeRuns.P) (lift A) _ _ _ 0 with c | c
    · exact c ▸ r
    rcases w.run_mono _ _ (under_le ToySizeRuns.P) (lift A) _ _ _ 0 with d | d
    · exact d ▸ r'
    have z : ∀ x : End 2 Unit, x.isFound → x.code = none := fun x c => by cases x <;> first | rfl | cases c
    exact (z _ d).trans ((z _ c).symm.trans r)
  have m0 : ∀ a ch, Moves (asks a ch) 1 := fun _ _ => ⟨by omega, fun r => by dsimp only; split <;> trivial⟩
  have m1 : ∀ v, Moves (raised v) 6 := fun v => ⟨by omega, fun _ => ⟨by omega, fun r => by
    dsimp only; split
    · exact ⟨by omega, fun r => by cases r <;> first | trivial | exact ⟨by omega, fun r => by dsimp only; split <;> trivial⟩⟩
    · trivial⟩⟩
  have m2 : ∀ q f, Moves (later q f) 6 := fun q f => by
    refine ⟨by omega, fun _ => ⟨by omega, fun r => ?_⟩⟩
    cases r <;> try trivial
    refine ⟨by omega, fun _ => ⟨by omega, fun r => ?_⟩⟩
    cases r <;> try trivial
    exact ⟨by omega, fun r => by dsimp only; split; exacts [m0 _ _, trivial]⟩
  refine ⟨k _ _ (m1 _) ?_, k _ _ (m1 _) ?_, k _ _ (m2 ..) ?_, k _ _ (m2 ..) ?_, k _ _ (m2 ..) ?_⟩ <;> clear k <;>
    revert s <;> decide +kernel
end WalkPrivacy.WalkResults
