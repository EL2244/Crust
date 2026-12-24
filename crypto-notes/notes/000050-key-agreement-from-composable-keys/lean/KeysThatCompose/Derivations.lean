import KeysThatCompose.Derivations.Sampling
import KeysThatCompose.Derivations.Stairs
import KeysThatCompose.Walk

/-!
# Key agreement from a derivation (Sections 3.2, 3.3, 7 and 8)

A derivation that leads from a line that looks true to a line that is visibly false can be run as a key agreement.

* `Lines`: a statement is a stair. Alice commits to her bit by giving Bob a *holding* of a line, with her bit as its
  value.
* `Rounds`: how inferences are wired together to lead from one line to the next.
* `Rules`, `Triples`, `Commutator`, `Cases`: an inference for each rule of Table 2.
* `Sharing`, `Rails`: an inference is a relay. A real request gets Bob a holding of the next line (`Round.Valid.hold`),
  a dummy gets him nothing (`Round.Valid.hide`), and what he holds can be sent on as his next request
  (`Line.HeldBy.relay`).
* `Stairs`: so the lines form a staircase with perfect relays, at the top of which Eve sees only the first line.
* `Efficient`, `EfficientRules`, `EfficientCases`, `RandomSpan`, `Sampling`: all this takes polynomial time.
-/

noncomputable section
namespace KeysThatCompose.Derivations
open Complexity Cryptography Filter

-- Messages are deeply nested tables, so the terms for their codes are long.
set_option synthInstance.maxSize 1024

variable {L : Level} [Robust L] {I V W M G X Slot : ℕ → Type}
  [∀ n, Coded (I n)] [∀ n, Bits (I n)] [∀ n, Coded (Idx (I n))] [∀ n, Coded (X n)] [∀ n, Bits (X n)]
  [∀ n, Coded (Idx (X n))] [∀ n, Coded (G n)] [∀ n, Group (G n)] [∀ n, MulAction (G n) (X n)]
  [∀ n, Coded (V n)] [∀ n, Fintype (V n)] [∀ n, Coded (W n)] [∀ n, Fintype (W n)] [∀ n, Coded (Slot n)]
  [∀ n, Fintype (Slot n)] [∀ n, Coded (M n)] [∀ n, Fintype (M n)] [∀ n, AddCommGroup (M n)] [∀ n, Module F2 (M n)]

/-- From a public input in `I n`, the parties compute a derivation of `m n` rounds and a base point in polynomial time.
Everything about the derivation has polynomial size. -/
structure Runnable (D : ∀ n, I n → Derivation (V n) (W n) (M n) (G n) (X n) (Slot n)) (x : ∀ n, I n → X n) (m : ℕ → ℕ) :
    Prop where
  derivation : PDerivation (ext enc I) fun p => D p.1 p.2
  point : PTime (ext enc I) fun p => x p.1 p.2 := by ptime
  rounds : PTime enc m := by ptime
  inputs : PSpace enc I := by ptime
  points : PSpace enc X := by ptime
  action : PAction enc G X := by ptime
  shares : Listed enc V := by ptime
  gates : Listed enc W := by ptime
  slots : Listed enc Slot := by ptime
  summaries : Listed enc M := by ptime
  add : PAdd enc M := by ptime

namespace Runnable
variable {D : ∀ n, I n → Derivation (V n) (W n) (M n) (G n) (X n) (Slot n)} {x : ∀ n, I n → X n} {m : ℕ → ℕ}
  {μ : ∀ n, Law (I n)}

theorem pstaircase (h : Runnable D x m) :
    PStaircase (ext enc I) fun p => (D p.1 p.2).staircase (x p.1 p.2) (m p.1) := by
  obtain ⟨⟨line, prepare, premise, round, read⟩, point, rounds, -, -, action, shares, gates, slots, summaries, add⟩ := h
  constructor <;> dsimp only [Derivation.staircase, Derivation.receive] <;>
    ptime [PLine.scheme, PLine.papprox_shuffles, PRound.papprox_choices, PRound.ptime_reply, PRound.ptime_receive]

theorem papprox_afterOpening (h : Runnable D x m) : PApprox (ext enc fun n => I n × Holding (V n) (X n)) fun p =>
    (D p.1 p.2.1).afterOpening (x p.1 p.2.1) (m p.1) p.2.2 := by
  obtain ⟨plan, real, dummy, ask, choices, reply, -, -⟩ := h.pstaircase
  obtain ⟨⟨line, -, premise, -, -⟩, point, rounds, -, -, action, shares, gates, slots, summaries, -⟩ := h
  unfold Derivation.afterOpening Staircase.stop Staircase.exchange Line.holding shuffled
  ptime [PLine.papprox_shuffles]

/-- **The protocol of Section 7.3.** If the first line hides Alice's bit and the last line reveals it, then the parties
agree on a key. -/
theorem keyAgreement (h : Runnable D x m) (hμ : PApprox enc μ) (valid : ∀ᶠ n in atTop, ∀ w, (D n w).Valid (x n w) (m n))
    (reveals : L fun n _ ε => ((μ n).pr fun w => ¬(D n w).Reveals (x n w) (m n)) ≤ ε)
    (hides : L fun n => Hides (μ n) fun w => ((D n w).line 0).holding (x n w)) :
    KeyAgreementIn (fun n => 2 * m n + 3) L :=
  have ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := h
  keyAgreement_of_exact (St := fun n w => (D n w).staircase (x n w) (m n)) h.pstaircase hμ h.rounds
    (Robust.error_le reveals (valid.mono fun n valid => (μ n).pr_mono fun w => mt (valid w).isExact))
    (Hides.process (f := fun n w => (D n w).afterOpening (x n w) (m n)) hides h.papprox_afterOpening
      (valid.mono fun _ valid w => (valid w).stop_zero))

/-- It is enough that the first line hides her bit on a fraction `1 / q n` of the public inputs. The parties run the
derivation on many inputs and add up the bits. -/
theorem keyAgreement_of_sometimesHides {q : ℕ → ℕ} (h : Runnable D x m) (hμ : PApprox enc μ) (hq : PTime enc q)
    (pos : ∀ᶠ n in atTop, 0 < q n) (valid : ∀ᶠ n in atTop, ∀ w, (D n w).Valid (x n w) (m n))
    (reveals : L fun n _ ε => ((μ n).pr fun w => ¬(D n w).Reveals (x n w) (m n)) ≤ ε)
    (hides : L fun n => SometimesHides (μ n) (fun w => ((D n w).line 0).holding (x n w)) (1 / q n)) :
    KeyAgreementIn (fun n => 2 * m n + 3) L :=
  have ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := h
  keyAgreement_of_sometimes_hidden (St := fun n w => (D n w).staircase (x n w) (m n)) h.pstaircase hμ h.rounds hq pos
    (Robust.error_le reveals (valid.mono fun n valid => (μ n).pr_mono fun w => mt (valid w).isExact))
    (SometimesHides.process (f := fun n w => (D n w).afterOpening (x n w) (m n)) hides h.papprox_afterOpening
      (valid.mono fun _ valid w => (valid w).stop_zero))

end Runnable
end KeysThatCompose.Derivations
