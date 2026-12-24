import OneWayActions.ZeroKnowledge.HonestVerifier

/-!
# Machines, NP and SZK, compared with those of the shared library

A machine can use its oracle and do whatever an ordinary machine does. With an oracle that is itself easy it can do nothing
more. A language in our NP is in the library's NP relative to the same oracle. For an easy oracle, languages in our NP and
SZK are in the library's NP and SZK.
-/

noncomputable section
namespace OneWayActions.Oracle
open Complexity Cryptography

variable {α : Type} [Coded α] {Y : α → Type} [∀ a, Coded (Y a)] {f : ∀ a, Y a} {O : Oracle}

/-- A machine can ask the oracle. -/
theorem computes_self (O : Oracle) : O.Computes O := computes_iff.2 (OTime.ask (O := fun _ => O) PTime.self)

/-- A machine can ignore the oracle. -/
theorem computes_of_polyTime (O : Oracle) (h : PolyTime f) : O.Computes f := computes_iff.2 h.ptime.oTime

/-- An easy oracle gives ordinary polynomial time. -/
theorem computes_iff_polyTime (easy : PolyTime O) : O.Computes f ↔ PolyTime f :=
  ⟨fun h => ((computes_iff.1 h).ptime (easy.ptime.pull _ PTime.var)).polyTime, O.computes_of_polyTime⟩

/-- It also gives ordinary sampling. -/
theorem draws_iff_samplable (easy : PolyTime O) {μ : ∀ a, Law (Y a)} : O.Draws μ ↔ Samplable μ := by
  simp only [Draws, Samplable, Oracle.Efficient, Cryptography.Efficient, computes_iff_polyTime easy]

/-- With an easy oracle, our zero-knowledge proofs put a language in the library's class SZK. -/
theorem InSZK.ordinary {L : Set α} (h : O.InSZK L) (easy : PolyTime O) : (PromiseProblem.ofSet L).InSZK := by
  obtain ⟨V, P, proof⟩ := h
  have sizes := proof.sizes.ptime
  obtain ⟨simulator, ε, draws, close⟩ := proof.exists_simulator
  refine ⟨V, P, ⟨?_, proof.complete, proof.sound⟩, simulator, ε, (draws_iff_samplable easy).1 draws, close⟩
  exact ⟨sizes.fst.polyTime, sizes.snd.fst.polyTime, sizes.snd.snd.fst.polyTime, sizes.snd.snd.snd.polyTime,
    (computes_iff_polyTime easy).1 proof.ask, (computes_iff_polyTime easy).1 proof.accepts⟩

/-- A language whose witnesses the oracle checks is in the library's class NP relative to the oracle. -/
theorem Checks.mem_NP {R : WitnessRelation} (h : O.Checks R) : language R.language ∈ withWitness (PWith {{x | O x}}) := by
  have instanceLength := h.instanceLength.ptime
  have parameter : PTime enc fun x : Σ n, Str (R.instanceLength n) => x.1 := PTree.self.fst
  have string : PTime enc fun x : Σ n, Str (R.instanceLength n) => x.2 := PTree.self.snd
  have witnessLength := h.witnessLength.ptime.pull _ parameter
  have check := h.holds.call (e := ext enc fun x : Σ n, Str (R.instanceLength n) => Str (R.witnessLength x.1))
    (n := fun p => p.1.1) (x := fun p => (p.1.2, p.2)) parameter.weaken (PTime.oTime (by ptime))
  have verifier : PIn (ext enc fun x : Σ n, Str (R.instanceLength n) => Str (R.witnessLength x.1))
      (fun p => R.holds p.1.1 (p.1.2, p.2)) (PWith {{x | O x}}) := pIn_PWith.2 ⟨_, rfl, by simpa using check⟩
  have strings : Recognized enc fun n => Str (R.instanceLength n) := by ptime
  exact PIn.language_mem
    (PIn.exists_bounded (q := fun (x : Σ n, Str (R.instanceLength n)) w => R.holds x.1 (x.2, w)) verifier)
    (.sigma .nat (strings.pull _ PTime.var))

/-- With an easy oracle, it is in NP. -/
theorem Checks.ordinary {R : WitnessRelation} (h : O.Checks R) (easy : PolyTime O) : language R.language ∈ NP := by
  obtain ⟨V, ⟨_, rfl, M⟩, short⟩ := h.mem_NP
  refine ⟨V, mem_P_iff.2 ((computes_iff_polyTime easy).1 (computes_iff.2 ?_)), short⟩
  simpa using PolyTimeWith.oTime M

end OneWayActions.Oracle
