import ApproximateObfuscation.Statements
import ApproximateObfuscation.Limits.InputLength
import ApproximateObfuscation.Limits.Learning
import ApproximateObfuscation.Limits.Necessity
import Shared.Probability.Part

/-!
# Three limits (Section 1)

A family as in Theorem 1.1 cannot be learned from random examples, and this gives a one-way function. Whatever can be learned can
be approximately obfuscated, so even the bare impossibility needs some assumption. And at agreement one half, a circuit can
follow two members of a family equally well.
-/

set_option synthInstance.maxSize 2048

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography

/-- It is hard to find a key that fits given examples. -/
theorem oneWayFunctionsAreNecessary : OneWayFunctionsAreNecessary := fun 𝒜 F hF hides extractable => by
  have rest := hF.rest.ptime
  have inputs := hF.inputs.ptime
  have outputs := hF.outputs.ptime
  have count : PTime enc F.enoughExamples := by unfold Family.enoughExamples; ptime
  exact (F.cannotInvert_tabulate hF hides extractable count).oneWayFunctionsExist
    (by unfold Family.tabulate; efficient [hF.eval.call₂]) (by ptime) (by ptime)

/-- The obfuscator learns the circuit from random examples, and so does the simulator. -/
theorem obfuscatorsIfPEqualsNP : ObfuscatorsIfPEqualsNP := fun collapse ε hε => by
  obtain ⟨m, learn, hm, fast, close⟩ := exists_learner collapse hε (e := (enc : ℕ × ℕ × ℕ → Tree)) (a := (·.1)) (b := (·.2.1))
    (s := fun p => p.2.2 - p.1 - p.2.1) (by ptime) (by ptime) (by ptime)
  refine ⟨fun C => (examples _ C.run).map fun E => ⟨_, learn (C.inputs, C.outputs, C.size) E⟩,
    ⟨⟨1, fun C _ C' mem => ?_⟩, fun C _ => ?_, fun A hA => ?_⟩, ?_⟩
  · obtain ⟨E, -, rfl⟩ := Law.mem_support_map.1 mem
    simp only [poly, pow_one]
    omega
  · have shape (s : ℕ) (h : s = C.gates) : ∃ D : Gates (Fin C.inputs) (Fin C.outputs) s, D.run = C.run := h ▸ ⟨C.2.2.2, rfl⟩
    obtain ⟨D, same⟩ := shape (C.size - C.inputs - C.outputs) (by unfold AnyCircuit.size; omega)
    exact same ▸ close (C.inputs, C.outputs, C.size) D
  · obtain ⟨S, hS, same⟩ := exists_machine_on_examples (X := fun _ => Unit) (a := fun p : ℕ × ℕ × ℕ => p.1) (b := (·.2.1))
      (by ptime) (by ptime) (by ptime) hm (fun p v => A ⟨p.1, p.2.1, _, learn p v.2⟩) (by ptime [hA.call])
    exact ⟨S, _, OracleMachine.isEfficient_iff.2 hS, .zero,
      fun C _ => abs_nonpos_iff.2 (sub_eq_zero.2 (same (C.inputs, C.outputs, C.size) () C.run).symm)⟩
  · have learner : Efficient fun p E => (⟨_, learn p E⟩ : Netlist (Fin p.1) (Fin p.2.1)) := by efficient
    have shape : PTime enc fun C : AnyCircuit => (C.inputs, C.outputs, C.size) := by
      unfold AnyCircuit.size AnyCircuit.inputs AnyCircuit.outputs AnyCircuit.gates
      ptime
    have count := hm.pull _ shape
    have inputs : PTime enc AnyCircuit.inputs := shape.fst
    refine samplable_iff.2 (.map ?_ (learner.call shape.weaken .var))
    unfold examples AnyCircuit.run
    ptime

/-- A circuit follows one key when its first input bit is 0, and another when it is 1. No extractor can usually name both
secrets. -/
theorem noExtractionAtOneHalf : NoExtractionAtOneHalf := by
  intro F n secret input Ext
  let first : Fin (F.inputs n) := ⟨0, input⟩
  let κ (b : F2) : F.Key n := (fun _ => b, 0)
  obtain ⟨C, mixes⟩ := exists_netlist_run_eq fun x => F.eval n (κ (x first)) x
  have near (b : F2) : distance C.run (F.eval n (κ b)) ≤ 1 / 2 := by
    have half : ((unif (Str (F.inputs n))).pr fun x => ¬x first = b) = 1 / 2 := by
      rw [pr_unif_comp (law_apply (K := fun _ => F2) first) (¬· = b), Law.pr_not, pr_unif_eq]
      norm_num
    exact (Law.pr_mono _ fun x differs eq => differs (by rw [mixes, ← eq])).trans half.le
  by_contra! finds
  exact zero_ne_one (congrFun (eq_of_half_lt_pr (finds _ _ (near 0)) (finds _ _ (near 1))) ⟨0, secret⟩)

end ApproximateObfuscation
