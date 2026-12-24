import WalkPrivacy.ToyRunMints
/-! Runs of 𝒢* on the toy ledger (one hash, fixed seeds, Check passes), by the kernel. -/
noncomputable section
namespace WalkPrivacy.WalkResults
open PrunedLedger WalkPrivacy World
variable {Q : ℕ} {Tau Td Ξ St In X Str Os D₁ D₂ Pt Rc Ob : Type}
  (w : World 2 Q Tau Td Ξ Unit St In X Str Os D₁ D₂ Pt Rc Ob) (τ : Tau) (ξ : Ξ) (a : Rq Q St X Str Os → List Rc × Option Ob)
/-- the output of side s, or none if a form meets g first -/
def ends (g : Test 2) (s : Bool) (A : AdvBox 2) : Option Bool :=
  (w.byte ToySizeRuns.P ToySizeRuns.S False g s End.code τ ξ toyE (lift A) (.init (·.tx ToySizeRuns.H)) ⟨[], [], []⟩ ⟨[], []⟩ 0).eval id a
variable (hc : ∀ m, w.chk τ m ()) (hQ : 6 ≤ Q) (s : Bool)
include hc hQ

/-- A remix from known words (epoch of Y, fee of Y') is no stray and counts as its plan: the change at its fee and the
output are credited, the change at the other fee and the input are not.  A foreign form with new words passes; with
the input of a plan it does not count, by the rule on transparent inputs.  A mint is credited; without its clear values it does not count. -/
theorem remix_runs : let e := ends w τ ξ a (stray ToySizeRuns.P) s
    e (start fun _ Y Y' => .out (Y.e = 0 ∧ Y.fee = 1 ∧ Y'.e = 1 ∧ Y'.fee = 2)) = some true ∧
    e (credit 1 (chg 2) remix) = some true ∧ e (credit 1 paid remix) = some true ∧
    e (credit 0 (chg 1) remix) = some true ∧ e (credit 0 used remix) = some true ∧
    e (credit 1 used fun _ _ => foreign 5 12) = some true ∧ e (minted 1 true) = some true ∧
    ∀ b < 2, e (credit b used fun _ _ => foreign 77 12) = some false ∧ e (minted b false) = some false := by
  have k : ∀ A b, Moves A 6 → toyRun (above ToySizeRuns.P) s A = some b → ends w τ ξ a (stray ToySizeRuns.P) s A = some b := fun A b m r => by
    rw [toyRun, ← run_lift _ _ w hc (ξ := ξ) (a := a) _ A 6 0 _ _ _ m (by omega)] at r
    rw [ends, byte_eval]
    rcases w.run_mono _ _ (le_over ToySizeRuns.P) (lift A) _ _ _ 0 with c | c
    · exact c ▸ r
    · generalize World.run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = x at r c; cases x <;> cases c; cases r
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := runs1 s
  exact ⟨k _ _ (moves_start _ fun _ _ _ => trivial) r8, k _ _ (moves_credit ..) r1, k _ _ (moves_credit ..) r3,
    k _ _ (moves_credit ..) r2, k _ _ (moves_credit ..) r4, k _ _ (moves_credit ..) r5,
    k _ _ (moves_minted ..) (runs3 s).1, fun
      | 0, _ => ⟨k _ _ (moves_credit ..) r7, k _ _ (moves_minted ..) (runs3 s).2.1⟩
      | 1, _ => ⟨k _ _ (moves_credit ..) r6, k _ _ (moves_minted ..) (runs3 s).2.2⟩⟩

/-- Stray: another fee with the old change, the action words of another epoch, a fee above w, a foreign form with a change
commitment or a descriptor of Y.  And ε* is needed: a form of the plan with a wrong change tells the sides apart. -/
theorem stray_runs : let e := ends w τ ξ a (stray ToySizeRuns.P) s
    let win := credit 1 (fun t => if t then paid t else chg 1 t) fun Y _ => {Y with cms := 14}
    e (credit 1 paid fun Y _ => {Y with fee := 2}) = none ∧ e (credit 1 paid fun Y Y' => {Y with pairs := Y'.pairs}) = none ∧
    e (credit 1 paid fun Y _ => {Y with fee := 9}) = none ∧ e (credit 1 used fun Y _ => foreign 5 Y.cms) = none ∧
    e (credit 1 used fun Y _ => {foreign 5 12 with eff := ⟨1, 0, 5, [], [], Y.eff.A⟩}) = none ∧
    e win = none ∧ ends w τ ξ a none' s win = some s := by
  have k : ∀ b x f, toyRun (under ToySizeRuns.P) s (credit b x f) = none → ends w τ ξ a (stray ToySizeRuns.P) s (credit b x f) = none :=
    fun b x f r => by
      rw [toyRun, ← run_lift _ _ w hc (ξ := ξ) (a := a) _ _ 6 0 _ _ _ (moves_credit ..) (by omega)] at r
      rw [ends, byte_eval]
      rcases w.run_mono _ _ (under_le ToySizeRuns.P) (lift (credit b x f)) _ _ _ 0 with c | c
      · exact c ▸ r
      · generalize World.run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = x at c ⊢; cases x <;> first | rfl | cases c
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := runs2 s
  refine ⟨k _ _ _ r1, k _ _ _ r2, k _ _ _ r3, k _ _ _ r4, k _ _ _ r5, k _ _ _ r6, ?_⟩
  have := (run_lift _ _ w hc (ξ := ξ) (a := a) (fun _ _ _ _ _ => false) _ 6 0 _ _ _ (moves_credit ..) (by omega)).trans r7
  rw [ends, byte_eval]
  simp only [Bool.false_eq_true] at this
  exact this
end WalkPrivacy.WalkResults
