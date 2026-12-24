import Vrf.Transparency.Witness.Changes
import Vrf.Transparency.Witness.Extract
/-! # Pins of extraction and of marks -/
noncomputable section
namespace Vrf.Transparency.Extract.Small
open Classical Common Vrf.Nizk Merkle Toy
/-- All roots have one hash. -/
def E' : Env _ (Two (Hashes (fun _ : Empty => Unit) Unit Unit Unit Unit Unit Nd) fun _ : Empty => Unit) :=
  .fixed fun | .inl (.inl _) => () | .inl (.inr (.inl _)) => () | .inl (.inr (.inr (.root ..))) => .root () (.leaf () (.wrap ()))
             | .inl (.inr (.inr a)) => (free []).hash a | .inr _ => ()
/-- A false absence wins the game. -/
theorem absent_wins : E'.Pr ((·.1.1) <$> (sent s.L.rel).ideal true
    (game s (server true true) fun _ _ => pure ⟨(), ⟨(), none, [], none⟩, [((), ())], (), ()⟩)) = 1 := by
  rw [Env.Pr, E', Env.law_fixed]; show ((PMF.pure _ : PMF Prop) True).toReal = _
  simp [sent, s, directory, leaves, pre, below, leafAt, find, free, Labelling.rel]
end Vrf.Transparency.Extract.Small

namespace Vrf.Transparency.Anchored.Changed.Small
open Toy
open Anchored.Small (c entry p₀ p₁ H₀)
/-- A marked anchor. -/
def markAt (p : Pk Bool F8) (e : ℕ) : Placed Bool F8 F8 := (p, entry H₀ p 1 1 1 .carried 7 e)
/-- Each clause of `Keeps` refuses something beside a later mark: a lost mark, a lost record of an earlier generation, and a mark
on a name that had no update left out. -/
theorem keeps_pin : ¬ hit.Keeps ρ [markAt p₀ 0] [markAt p₁ 2] ∧ ¬ ({ hit with j := 1 } : Fk F8).Keeps ρ [(p₀, upd)] [markAt p₁ 2] ∧
    ¬ (drop 7).Keeps ρ [(p₀, reg)] [(p₀, reg), markAt p₁ 2] ∧ hit.Keeps ρ [(p₀, reg)] [(p₀, reg), markAt p₁ 2] := by decide +kernel
end Vrf.Transparency.Anchored.Changed.Small
