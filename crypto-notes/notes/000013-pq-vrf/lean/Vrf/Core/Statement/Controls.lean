import Vrf.Core.Statement.PinsGroup
import Vrf.Core.Statement.Reductions
/-! # Pins on the notions of the laws, and controls on their premises and terms -/
noncomputable section
namespace Vrf.Core.Pins
open Classical Common Quantum

/-- Which pairs are matched, that the side decides who proves, and that a scheme with a blind simulator hides it. -/
def Sided : Prop :=
  (∀ b, let w (l : List ((circle.system 2 false).Ask ⊕ circle.Either 2)) :=
      (circle.system 2 false).real .closed ((circle.side 2 b).run fun _ => makes (l.map .inr) True)
    let pair i j k x := Sum.inr ((i, j), [k], x, 5, false); let out i x := Sum.inl (.output (i, x))
    let prove i k x := Sum.inl (.act (.prove i [k] x 5 false))
    w [pair 0 1 1 3, pair 0 1 1 3] = 1 ∧ w [pair 0 1 1 3, pair 1 0 1 3] = 1 ∧ w [pair 0 1 1 3, pair 0 0 1 3] = 0 ∧
    w [pair 0 1 1 3, pair 1 1 1 3] = 0 ∧ w [pair 0 1 1 3, pair 0 0 1 4] = 1 ∧ w [pair 0 1 1 3, out 0 3] = 0 ∧ w [out 1 3, pair 0 1 1 3] = 0 ∧
    w [pair 0 1 1 3, out 0 4] = 1 ∧ w [pair 0 1 1 3, prove 0 1 3] = 0 ∧ w [pair 0 1 1 3, prove 0 2 3] = 1 ∧ w [pair 0 1 2 3, out 0 3] = 1) ∧
  (badge true).anonymous 2 .closed (fun k => (fun r => k 0 ≠ k 1 ∧ r = some (some (k 1), ())) <$>
    right (right (call ((0, 1), [k 0, k 1], (), (), ())))) = 1 / 2 ∧
  ∀ A, (badge false).anonymous 2 .closed A = 0
/-- An oracle that changes its answer at each call is no table, and there a fork holds no wrong output. -/
def NeedsTables : Prop :=
  let E : Env Unit fun _ => Bool := ⟨Bool, .pure false, fun _ s => .pure (s, !s)⟩
  let S : Verifier Unit fun _ => Bool := ⟨Unit, Unit, Bool, Bool, fun _ _ p => pure (some p)⟩
  let A : Unit → Prog Unit (fun _ => Bool) (S.Claim × Bool) := fun _ => pure (((), (), false), true)
  S.forks E A = 1 ∧ S.wrong E ⟨fun _ _ => some <$> call (), fun _ _ _ => trivial⟩ (S.pair.run A) = 0 ∧ ¬ Tabled E (fun _ => true) ∧ ¬ Whole E
/-- The output is the secret key, a bit, and no proof is given. -/
@[reducible] def secretBit : Scheme Empty Nothing :=
  { PK := Unit, In := Unit, Out := Bool, Proof := Unit, SK := Bool, Aux := Unit, Leak := Unit, keygen := ((), ·) <$> sample bit,
    verify := fun _ _ _ => pure none, eval := fun _ k _ => pure (some k), prove := fun _ k _ _ => pure ((none, ()), k) }
/-- The term for guessing is reached, two users are predicted more often than one, corruption helps if it opens nothing, and a refused
request is counted. -/
def NeedsTerms : Prop :=
  (let S := secretBit.system (secretBit.lasting 1); let A := asks S [] [((0, ()), true)]
    S.chance .closed (S.predicts 1) A = 1 / 2 ∧ S.pseudorandom .closed (fun _ => bit) ((S.checks 1).run A) = 0) ∧
  (let U := secretBit.lasting 2; let S := secretBit.system U; let A := asks S [] [((0, ()), true), ((1, ()), true)]
    let one := secretBit.system (Scheme.alone U)
    S.chance .closed (S.predicts 2) A = 3 / 4 ∧
      ∀ j, one.chance .closed (one.predicts 2) ((Scheme.embeds U j (Scheme.guessesOf U j 2)).run A) = 1 / 2) ∧
  (∀ c, let S := secretBit.system { secretBit.lasting 1 c with theft := fun _ => ∅ }
    S.chance .closed (S.predicts 1) (fun _ => (fun k => [((0, ()), k.getD true)]) <$> req S (.act (.corrupt 0))) = if c then 1 else 1 / 2) ∧
  let U := secretBit.lasting 1; let w l := (secretBit.system U).chance .closed (Scheme.refused U) (asks _ l ())
  w [.act (.prove 0 () ())] = 1 ∧ w [.output (0, ()), .act (.corrupt 0)] = 0
/-- Code with one call of its own at the end meets the counts from 1 on. -/
def Counting : Prop := let c : Code Unit (fun _ : Unit => Bool) Unit Unit (fun _ : Unit => Bool) Bool := thenDo fun _ => call ()
  ∀ n, (Relays c id n ↔ 1 ≤ n) ∧ ((∀ A, Lifted c (fun _ => true) (fun _ => true) n A) ↔ 1 ≤ n)
end Vrf.Core.Pins
