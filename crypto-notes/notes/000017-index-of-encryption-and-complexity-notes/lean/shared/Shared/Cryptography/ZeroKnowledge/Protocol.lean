import Shared.Cryptography.Definitions.ZeroKnowledge
import Shared.Cryptography.Efficient
import Shared.Cryptography.ZeroKnowledge.Circuits
import Shared.Cryptography.ZeroKnowledge.Guessing

/-! # The guessing game

The verifier picks a secret, and sends a sample of a law that depends on it. The prover has to name the secret. If the laws are
almost disjoint it almost always can, and then the verifier hears only what it knew already. If they are almost equal, the prover
can do little better than guess. With a secret of two bits, that brings the error below 1/3. -/

noncomputable section
namespace Cryptography
open Complexity

/-- The verifier's first `t` coins are its secret `s`, and the others are `ρ`. It asks `g s ρ`, and accepts the answer `s`. -/
abbrev guessingGame {t r m : ℕ} (g : Str t → Str r → Str m) : Verifier where
  coins := t + r
  rounds := 1
  questionLength := m
  answerLength := t
  ask v := g (fun i => v.1 (Fin.castAdd r i)) fun i => v.1 (Fin.natAdd t i)
  accepts v := decide (v.2.map Prod.snd = [fun i => v.1 (Fin.castAdd r i)])

namespace guessingGame
variable {t r m : ℕ} (g : Str t → Str r → Str m)

theorem view_eq (P : (guessingGame g).Prover) : (guessingGame g).view P = (unif (Str t × Str r)).bind fun c =>
    (P [] (g c.1 c.2)).map fun a => (Fin.append c.1 c.2, [(g c.1 c.2, a)]) := by
  have split : (law fun c : Str t × Str r => Fin.append c.1 c.2) = unif (Str (t + r)) :=
    law_bijective (Fin.appendEquiv t r).bijective
  show ((unif (Str (t + r))).bind fun c =>
    (P [] ((guessingGame g).ask (c, []))).map fun a => (c, [((guessingGame g).ask (c, []), a)])) = _
  simp only [← split, law_bind, Fin.append_left, Fin.append_right]

theorem acceptance_eq (P : (guessingGame g).Prover) :
    (guessingGame g).acceptance P = (unif (Str t)).ex fun s => ((law (g s)).bind (P [])).pr (· = s) := by
  simp [Verifier.acceptance, view_eq, ex_unif_pair]

/-- The simulator gives the right answer, since it chose the secret itself. -/
def simulator : Law (guessingGame g).View := law fun c : Str t × Str r => (Fin.append c.1 c.2, [(g c.1 c.2, c.1)])

variable {g} {guess : Str m → Str t} {ε : ℝ}

theorem complete (h : ∀ s, (law (g s)).pr (guess · ≠ s) ≤ ε) :
    1 - ε ≤ (guessingGame g).acceptance fun _ q => .pure (guess q) := by
  rw [acceptance_eq]
  refine Law.const_le_ex _ fun s => show _ ≤ (law (g s)).pr (guess · = s) from ?_
  linarith [((law (g s)).pr_not (guess · = s)).ge.trans (h s)]

theorem zeroKnowledge (h : ∀ s, (law (g s)).pr (guess · ≠ s) ≤ ε) :
    Close ε (simulator g) ((guessingGame g).view fun _ q => .pure (guess q)) := by
  rw [view_eq]
  refine (Close.of_bad (unif (Str t × Str r)) (bad := fun c => guess (g c.1 c.2) ≠ c.1) fun c right => ?_).mono ?_
  · rw [not_not.1 right, Law.map_pure]
  · rw [pr_unif_prod]
    exact Law.ex_le_const _ h

theorem sound {ν : Law (Str m)} (h : ∀ s, Close ε (law (g s)) ν) (P : (guessingGame g).Prover) :
    (guessingGame g).acceptance P ≤ 1 / 2 ^ t + ε := by
  rw [acceptance_eq]
  refine (Law.ex_mono _ fun s => ((h s).bind_left (P [])).pr_le (· = s)).trans_eq ?_
  rw [Law.ex_add, Law.ex_const, ex_unif, Law.sum_pr]
  simp

variable {α : Type} [Coded α] {r m : α → ℕ} {g : ∀ x, Str t → Str (r x) → Str (m x)} (hr : PTime enc r)
  (hg : PTime (ext (ext enc fun _ => Str t) fun p => Str (r p.1)) fun q => g q.1.1 q.1.2 q.2)
include hr hg

theorem isEfficient (hm : PTime enc m) : Verifier.IsEfficient fun x => guessingGame (g x) := by
  constructor <;> dsimp only <;> efficient

theorem samplable_simulator : Samplable fun x => simulator (g x) :=
  samplable_iff.2 (PSample.law (f := fun x (c : Str t × Str (r x)) => (Fin.append c.1 c.2, [(g x c.1 c.2, c.1)]))
    ((PSpace.cube (.const t)).prod (.cube hr)) (by ptime))

end guessingGame

namespace CircuitPair
variable (C : CircuitPair) {ε : ℝ}

/-- Two independent samples, from the circuits that the two bits of `s` choose. -/
def twoSamples (s : Str 2) : Law (Str (C.outputs + C.outputs)) :=
  ((C.output (s 0)).prod (C.output (s 1))).map fun y => Fin.append y.1 y.2

theorem exists_guess_twoSamples (far : 1 - ε ≤ C.distance) :
    ∃ guess : Str (C.outputs + C.outputs) → Str 2, ∀ s, (C.twoSamples s).pr (guess · ≠ s) ≤ 2 * ε := by
  obtain ⟨g, best⟩ := exists_guessError_eq C.output
  have once (b : F2) : (C.output b).pr (g · ≠ b) ≤ ε := by
    rw [guessError_eq_mean] at best
    rw [distance] at far
    rcases F2.eq_zero_or_one b with rfl | rfl <;>
      linarith [(C.output 0).pr_nonneg (g · ≠ 0), (C.output 1).pr_nonneg (g · ≠ 1)]
  refine ⟨fun q i => if i = 0 then g fun j => q (Fin.castAdd _ j) else g fun j => q (Fin.natAdd _ j), fun s => ?_⟩
  rw [twoSamples, Law.pr_map]
  refine (Law.pr_le_add _ (F := fun y => g y.1 ≠ s 0) (G := fun y => g y.2 ≠ s 1) fun y wrong => ?_).trans ?_
  · refine not_and_or.1 fun right => wrong (funext (Fin.forall_fin_two.2 ?_))
    simp only [Fin.append_left, Fin.append_right]
    exact right
  · rw [← Law.pr_map _ Prod.fst (g · ≠ s 0), ← Law.pr_map _ Prod.snd (g · ≠ s 1), Law.prod_map_fst, Law.prod_map_snd]
    linarith [once (s 0), once (s 1)]

theorem close_twoSamples (near : C.distance ≤ ε) (s : Str 2) : Close (ε + ε) (C.twoSamples s) (C.twoSamples fun _ => 1) := by
  have once (b : F2) : Close ε (C.output b) (C.output 1) := by
    rcases F2.eq_zero_or_one b with rfl | rfl
    exacts [statDist_le_iff.1 near, .of_eq rfl ((statDist_nonneg ..).trans near)]
  exact ((once (s 0)).prod (once (s 1))).map _

end CircuitPair

/-- A problem that can be polarized has a statistical zero-knowledge proof with one question and an answer of two bits. -/
theorem _root_.Complexity.PromiseProblem.Polarizable.exists_laconic_proof {α : Type} [Coded α] {A : PromiseProblem α}
    (h : A.Polarizable) :
    ∃ V P, IsInteractiveProof A V P ∧ IsHonestVerifierZeroKnowledge A V P ∧ ∀ x, (V x).rounds = 1 ∧ (V x).answerLength = 2 := by
  classical
  obtain ⟨C, hC, far, near⟩ : ∃ C : α → CircuitPair, PTime enc C ∧
      (∀ x ∈ A.yes, 1 - 1 / 2 ^ (codeLength x + 5) ≤ (C x).distance) ∧
      ∀ x ∈ A.no, (C x).distance ≤ 1 / 2 ^ (codeLength x + 5) :=
    let ⟨f, hf, far, near⟩ := h
    have input : PTime enc fun x : α => (x, codeLength x + 5) := by ptime
    ⟨_, hf.ptime.pull _ input, fun x hx => far x hx _, fun x hx => near x hx _⟩
  have small (n : ℕ) : (1 : ℝ) / 2 ^ (n + 5) ≤ 1 / 32 :=
    one_div_le_one_div_of_le (by norm_num) (by rw [pow_add]; linarith [one_le_pow₀ (n := n) (one_le_two (α := ℝ))])
  have negligible : Negligible fun n => 2 * (1 / 2 ^ (n + 5)) := Negligible.inv_two_pow.of_le (.of_forall fun n => by
    rw [abs_of_pos (by positivity), mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), pow_add]
    linarith [pow_pos (two_pos (α := ℝ)) n])
  have question : PSample (ext enc fun _ : α => Str 2) fun p => (C p.1).twoSamples p.2 := by
    unfold CircuitPair.twoSamples
    ptime
  obtain ⟨r, g, hr, hg, eq⟩ := question.common (f := fun x => (C x).twoSamples) (.const _)
  obtain ⟨guess, right⟩ : ∃ guess : ∀ x, Str ((C x).outputs + (C x).outputs) → Str 2,
      ∀ x ∈ A.yes, ∀ s, (law (g x s)).pr (guess x · ≠ s) ≤ 2 * (1 / 2 ^ (codeLength x + 5)) := by
    choose guess right using fun x => (C x).exists_guess_twoSamples (ε := 1 - (C x).distance) (by simp)
    exact ⟨guess, fun x hx s => by rw [← eq]; linarith [right x s, far x hx]⟩
  refine ⟨fun x => guessingGame (g x), fun x _ q => .pure (guess x q),
    ⟨guessingGame.isEfficient hr hg (by ptime), fun x hx => ?_, fun x hx cheat => ?_⟩,
    ⟨_, _, guessingGame.samplable_simulator hr hg, negligible, fun x hx => (guessingGame.zeroKnowledge (right x hx)).statDist_le⟩,
    fun _ => ⟨rfl, rfl⟩⟩
  · exact le_trans (by linarith [small (codeLength x)]) (guessingGame.complete (right x hx))
  · exact (guessingGame.sound (g := g x) (fun s => eq x s ▸ (C x).close_twoSamples (near x hx) s) cheat).trans
      (by linarith [small (codeLength x)])

end Cryptography
