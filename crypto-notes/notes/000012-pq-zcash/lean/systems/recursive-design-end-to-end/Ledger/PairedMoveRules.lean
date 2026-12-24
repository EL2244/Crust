import Ledger.AdmittedAdversaries
import Ledger.NoOpeningStop
import Ledger.ToyRuns
/-! Rules on moves, read on paired adversaries; an example -/
namespace PrunedLedger
variable {U : Nat} {P : Params}
/-- every move of side s meets ok -/
def AdvBox.Keeps (ok : Past U → Move U → Prop) (s : Bool) : AdvBox U → Past U → Prop
  | .out _, _ => True | .ask _ k, g => ∀ v, (k v).Keeps ok s g
  | .boxV _ _ _ k, g | .boxS _ _ _ k, g => k.Keeps ok s g | .look k, g => ∀ B, (k B).Keeps ok s g
  | .move m k, g => ok g (m.move s) ∧ ∀ r, (k r).Keeps ok s (g.after (m.move s) r)
theorem askCm_all {p : Adv U → Prop} (a : ∀ c k, (∀ v, p (k v)) → p (.ask c k)) :
    ∀ l {k : (Note Nat → Nat) → Adv U}, (∀ c, p (k c)) → p (askCm l k)
  | [], _, h => h _
  | _ :: l, _, h => a _ _ fun _ => a _ _ fun _ => askCm_all a l fun _ => h _
theorem walks_early {z} {K : Adv U} : ∀ l (g : Past U), K.EarlyOpen g → (l ≠ [] → K.EarlyOpen { g with just := false }) →
    (walks (.out z) K l).EarlyOpen g
  | [], _, a, _ => a
  | _ :: l, g, _, b => ⟨trivial, fun r => by
      dsimp only; split
      exacts [walks_early l _ (b nofun) fun _ => b nofun, trivial]⟩
theorem side_keeps {o s} (A : AdvBox U) : ∀ R g, A.Keeps Past.Admitted s g → (side2 P o s A R).EarlyOpen g := by
  induction A with
  | out => exact fun _ _ => id
  | ask c k ih | look k ih => exact fun R g h v => ih v R g (h v)
  | boxV _ _ _ _ ih | boxS _ _ _ _ ih => exact ih
  | move m k ih =>
    refine fun R g h B => askCm_all (p := (·.EarlyOpen g)) (fun _ _ => id) _ fun c => ?_
    split
    swap; trivial
    have a : (Adv.move (m.move s) fun r => side2 P o s (k r) (R.after m r)).EarlyOpen g := ⟨h.1, fun r => ih r _ _ (h.2 r)⟩
    refine walks_early _ _ a fun n => ?_
    cases m <;> first | exact absurd rfl n | exact a
/-- fresh z, the change and then an output opened early, a Credit at a wrong address; other accounts, payees,
inputs and kinds; a stop would output false -/
def pairsCredit : AdvBox 2 :=
  .move (.plan fun s => if s then (1, ⟨[], [(.addr 1 3, 7), (.addr 1 1, 30)], .addr 1 2, 3, 2, -40, 77, [4], 9, [9]⟩, .fresh 3)
    else (0, ⟨[], [(.addr 0 1, 30), (.addr 0 0, 7)], .addr 0 2, 3, 3, -40, 77, [4], 8, [9]⟩, .fresh 0)) fun
  | .words _ => .move (.opn 0 none 1) fun _ => .move (.opn 0 (some fun s => s.toNat) 0) fun _ =>
    .move (.release 0 [] 0 1) fun
    | .form Y _ =>
      .move (.credit fun s => if s then (1, 4, .out 0 0, [[Y]]) else (1, 9, .change 0 1, [[], [Y]])) fun
      | .words [0] =>
        .move (.plan fun s => if s then (1, ⟨[(3, .out 0 0), (1, .out 0 1)], [], .word 8, 37, 2, 0, 0, [], 9, []⟩, .fresh 1)
          else (0, ⟨[(1, .out 0 0)], [(.addr 1 0, 20)], .addr 0 2, 10, 3, 0, 0, [], 8, []⟩, .fresh 1)) fun _ =>
        .move (.release 1 [[Y]] 1 2) fun | .form .. => .out true | _ => .out false
      | _ => .out false
    | _ => .out false
  | _ => .out false
theorem pairsCredit_run : ∀ s, gameR ToySizeRuns.P ToySizeRuns.S (envR ToySizeRuns.S fun | .atom i => 1000 + i | .call t a => ToySizeRuns.H t a)
    (pairsCredit.side ToySizeRuns.P (·.tx ToySizeRuns.H) false s) ⟨[], [], []⟩ ⟨[], []⟩ = true := by decide +kernel
theorem pairsCredit_keeps (s) : pairsCredit.Keeps Past.Admitted s ⟨[], [], [], false⟩ := by
  cases s <;>
  · refine ⟨?_, fun r => ?_⟩; swap
    cases r <;> try trivial
    refine ⟨?_, fun _ => ⟨?_, fun _ => ⟨?_, fun r => ?_⟩⟩⟩; rotate_left 3
    cases r <;> try trivial
    refine ⟨?_, fun r => ?_⟩; swap
    simp only []; split; swap; trivial
    refine ⟨?_, fun _ => ⟨?_, fun r => by cases r <;> trivial⟩⟩
    all_goals simp [Past.Admitted, Past.Ok, Past.Valid, Pair.move, Past.after, Past.payee, nameOf, NoteName.at]
end PrunedLedger
