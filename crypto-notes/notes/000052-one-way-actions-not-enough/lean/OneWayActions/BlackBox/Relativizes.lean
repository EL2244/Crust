import OneWayActions.Statements
import OneWayActions.BlackBox.Boxes
import OneWayActions.BlackBox.Reductions

/-!
# Every fully black-box construction relativizes

The paper cites this from Reingold, Trevisan and Vadhan. Let a primitive be efficient and hard relative to an oracle, and
hand it to the construction. The scheme is efficient relative to the oracle, because the boxes are. And an efficient
eavesdropper cannot break it, because together with the reduction she would make a small circuit that breaks the primitive.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography Filter Oracle

variable {O : Oracle} {c : ℝ}

/-- The argument for any primitive. Its hardness is asked of all circuits that those of size `2 ^ (c n)` simulate. -/
theorem GivesPublicKeys.relativizes {boxes : List Oracle} {Hard : Oracle → ℕ → ℝ → Prop} (gives : GivesPublicKeys boxes Hard)
    (efficient : ∀ B ∈ boxes, O.Computes B) (pos : 0 < c)
    (hard : ∀ᶠ n : ℕ in atTop, ∀ B T, O.Simulates (2 ^ (c * n)) B T → Hard B n T) :
    O.HasKeyAgreement ∨ O.HasEncryption := by
  have box := computes_join efficient
  have harmless {View : Type} [Coded View] (eve : View → Law F2) (draws : O.Draws eve) :
      ∃ (E : Oracle) (coins : _), PolyTime coins ∧ eve = E.guess coins ∧
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, Hard (.join (E :: boxes)) n (2 ^ (c * n)) := by
    obtain ⟨E, coins, computes, few, same⟩ := draws.exists_guess
    obtain ⟨c', pos', simulates⟩ := (computes_join (List.forall_mem_cons.2 ⟨computes, efficient⟩)).simulates_exp pos
    exact ⟨E, coins, few, same, c', pos', by filter_upwards [hard, simulates] with n hard using hard _ _⟩
  obtain ⟨a, b, m, P, runs, secure⟩ | ⟨p, s, c, E, gen, enc, dec, secure⟩ := gives
  · exact .inl ⟨a, b, m, P, ⟨runs.messages, box.draws runs.secretA, box.draws runs.secretB, box.trans runs.sayA,
      box.trans runs.sayB, box.trans runs.keyA, box.trans runs.keyB⟩, fun eve draws => secure eve (harmless eve draws)⟩
  · exact .inr ⟨p, s, c, E, box.draws gen, box.draws enc, box.trans dec, fun eve draws => secure eve (harmless eve draws)⟩

namespace Statements

theorem BlackBoxFromActions.relativizes (construction : BlackBoxFromActions) (pos : 0 < c)
    (h : O.HasHardAction fun n => 2 ^ (c * n)) : O.HasKeyAgreement ∨ O.HasEncryption := by
  obtain ⟨A, efficient, hard⟩ := h
  obtain ⟨sampler, samples⟩ := efficient.points.exists_sampler
  have length := efficient.length.ptime
  have acts := efficient.act.computes_boxOf
  refine (construction A sampler efficient.length).relativizes (by simp [acts, samples]) pos ?_
  filter_upwards [hard] with n ⟨⟨fromRandom, fromEach⟩, pseudorandom, orbits⟩ B T simulates
  exact ⟨⟨simulates.hardToSolve fromRandom, fun x mem => simulates.hardToSolve (fromEach x mem)⟩,
    simulates.hardToDistinguish pseudorandom, fun x => (orbits x).trans simulates.smaller⟩

theorem BlackBoxFromHomomorphisms.relativizes (construction : BlackBoxFromHomomorphisms) (pos : 0 < c)
    (h : O.HasHomomorphicOneWayFunction fun n => 2 ^ (c * n)) : O.HasKeyAgreement ∨ O.HasEncryption := by
  obtain ⟨m, f, add, length, evaluates, adds, injective, homomorphic, hard⟩ := h
  have := length.ptime
  replace evaluates := evaluates.computes_boxOf
  replace adds := adds.computes_boxOf
  refine (construction m f add length injective homomorphic).relativizes (by simp [evaluates, adds]) pos ?_
  filter_upwards [hard] with n oneWay B T simulates using simulates.hardToSolve oneWay

theorem BlackBoxFromLanguages.relativizes (construction : BlackBoxFromLanguages) (pos : 0 < c)
    (h : O.HasHardLanguage fun n => 2 ^ (c * n)) : O.HasKeyAgreement ∨ O.HasEncryption := by
  obtain ⟨R, yes, no, checks, inSZK, samplesYes, samplesNo, solved, hard⟩ := h
  have := checks.instanceLength.ptime
  have := checks.witnessLength.ptime
  have tests := checks.holds.computes_boxOf
  obtain ⟨drawYes, drawsYes⟩ := samplesYes.exists_sampler
  obtain ⟨drawNo, drawsNo⟩ := samplesNo.exists_sampler
  have instances : Recognized enc fun n => Str (R.instanceLength n) := by ptime
  obtain ⟨Z, proves⟩ := inSZK.exists_proofSystem (.sigma .nat (instances.pull _ PTime.var))
  refine (construction R yes no drawYes drawNo Z checks.instanceLength checks.witnessLength solved).relativizes
    (by simpa [tests, drawsYes, drawsNo] using proves) pos ?_
  filter_upwards [hard] with n ⟨rarelyYes, alike⟩ B T simulates
  exact ⟨rarelyYes.trans simulates.smaller, simulates.hardToDistinguish alike⟩

end Statements
end OneWayActions
