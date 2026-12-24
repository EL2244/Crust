import StatisticalDifference.Oracle.Sampling

/-!
# Checks of the definition of `SZK^O`

The class contains SZK for every oracle, and for the empty oracle it is SZK itself.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography

variable {ι : Type} [Coded ι] {Y : ι → Type} [∀ x, Coded (Y x)] {f : ∀ x, Y x} {O : Oracle} {A : PromiseProblem ι}

theorem ComputedWith.of_polyTime (h : PolyTime f) : ComputedWith O f := computedWith_iff.2 h.ptime.oTime

theorem ComputedWith.polyTime (h : ComputedWith (fun _ => false) f) : PolyTime f :=
  ((computedWith_iff.1 h).ptime (.const false)).polyTime

theorem inSZKWith_of_inSZK (h : A.InSZK) : InSZKWith O A := by
  obtain ⟨V, P, ⟨hV, complete, sound⟩, S, ε, ⟨coins, g, hcoins, hg, draws⟩, hε, close⟩ := h
  have sizes := (hV.coins.ptime.pair (hV.rounds.ptime.pair (hV.questionLength.ptime.pair hV.answerLength.ptime))).polyTime
  exact ⟨V, P, S, ε, ⟨.of_polyTime sizes, .of_polyTime hV.ask, .of_polyTime hV.accepts⟩,
    ⟨coins, g, .of_polyTime hcoins, .of_polyTime hg, draws⟩, hε, complete, sound, close⟩

theorem inSZKWith_empty_iff : InSZKWith (fun _ => false) A ↔ A.InSZK := by
  refine ⟨?_, inSZKWith_of_inSZK⟩
  rintro ⟨V, P, S, ε, hV, ⟨coins, g, hcoins, hg, draws⟩, hε, complete, sound, close⟩
  have sizes := hV.sizes.polyTime.ptime
  have fast : Verifier.IsEfficient V := ⟨sizes.fst.polyTime, sizes.snd.fst.polyTime, sizes.snd.snd.fst.polyTime,
    sizes.snd.snd.snd.polyTime, hV.ask.polyTime, hV.accepts.polyTime⟩
  exact ⟨V, P, ⟨fast, complete, sound⟩, S, ε, ⟨coins, g, hcoins.polyTime, hg.polyTime, draws⟩, hε, close⟩

end StatisticalDifference
