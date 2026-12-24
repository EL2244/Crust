import Foundations.Bits.Strings
import Foundations.Prob.Hiding

/-! # Dialogues with a receiver

This is all that the last step of the proof knows about the cipher. A sender holds some data and works in R stages. In
each stage he needs the answers to some questions. He can't compute them, but he can compute a seed for each question.
His final data are the receiver's secret. From it she can compute the seeds of the questions whose answer is yes, and
she knows nothing about the others. -/

noncomputable section
namespace ManyRounds
open Pke Finset Classical

/-- The bit that says whether p holds. -/
def bitOf (p : Prop) : F2 := if p then 1 else 0

@[simp] theorem bitOf_eq_one {p : Prop} : bitOf p = 1 ↔ p := by
  by_cases h : p <;> simp [bitOf, h]

/-- Whenever the outcome is good, one circuit of size T computes Y from X. -/
def Computes {Ω α β : Type} [Bits α] [Bits β] (good : Ω → Prop) (T : ℕ) (X : Ω → α) (Y : Ω → β) : Prop :=
  ∃ f : α → β, HasCirc f T ∧ ∀ ω, good ω → f (X ω) = Y ω

/-- Random variables on the sample space Ω. Data are strings indexed by I, stage j has the questions `Q j`, and seeds have
n bits. -/
structure Dialogue (Ω I : Type) {R : ℕ} (Q : Fin R → Type) (n : ℕ) where
  /-- The outcomes on which everything works. -/
  good : Ω → Prop
  /-- What the sender holds before stage j. `data R` is the secret. -/
  data : ℕ → Ω → I → F2
  /-- The part of it that he keeps while he waits for the answers of stage j. -/
  record : ℕ → Ω → I → F2
  answer : ∀ j, Ω → Q j → F2
  seed : ∀ j, Ω → Q j → V n

namespace Dialogue
variable {Ω I : Type} {R n : ℕ} {Q : Fin R → Type} [Finite Ω] [Nonempty Ω] [Finite I] [∀ j, Fintype (Q j)]
  (Δ : Dialogue Ω I Q n)

/-- The seeds of the questions whose answer is yes, with `other` in place of the rest. -/
def yesSeeds (j : Fin R) (ω : Ω) (other : Q j → V n) : Q j → V n :=
  fun e => if Δ.answer j ω e = 1 then Δ.seed j ω e else other e

/-- The number of answers yes, in unary. -/
def count (j : Fin R) (ω : Ω) : Fin (Fintype.card (Q j) + 1) → F2 :=
  fun w => bitOf (#(univ.filter fun e => Δ.answer j ω e = 1) = w.val)

/-- Both parties work with circuits of size T. -/
structure Efficient (T : ℕ) : Prop where
  /-- The sender computes his record and the seeds, and he knows how many answers will be yes. -/
  ask : ∀ j : Fin R, Computes Δ.good T (Δ.data j) fun ω => (Δ.record j ω, Δ.seed j ω, Δ.count j ω)
  /-- With the answers, he goes on to the next stage. -/
  advance : ∀ j : Fin R, Computes Δ.good T (fun ω => (Δ.record j ω, Δ.answer j ω)) (Δ.data (j + 1))
  /-- From the secret, the receiver computes the answers and the seeds of those that are yes. -/
  read : ∀ j : Fin R, Computes Δ.good T (Δ.data R) fun ω => (Δ.answer j ω, Δ.yesSeeds j ω 0)

omit [Finite Ω] [Nonempty Ω] in
theorem Efficient.mono {Δ : Dialogue Ω I Q n} {T T' : ℕ} (h : Δ.Efficient T) (le : T ≤ T') : Δ.Efficient T' where
  ask j := (h.ask j).imp fun _ => And.imp_left (·.mono le)
  advance j := (h.advance j).imp fun _ => And.imp_left (·.mono le)
  read j := (h.read j).imp fun _ => And.imp_left (·.mono le)

/-- The seeds of the answers no are nearly uniform, even given the secret and the sender's record. -/
def Hides (ε : ℝ) : Prop := ∀ j : Fin R,
  Close ε (law fun ω => (Δ.data R ω, Δ.record j ω, Δ.answer j ω, Δ.seed j ω))
    (law fun p : Ω × (Q j → V n) => (Δ.data R p.1, Δ.record j p.1, Δ.answer j p.1, Δ.yesSeeds j p.1 p.2))

end Dialogue

/-- Seeds of n bits can be stretched to any length P up to 2^E, with n² gates for each bit, at the security level E. -/
def HasGenerators (n E : ℕ) : Prop :=
  ∀ P ≤ 2 ^ E, ∃ G : V n → V P, HasCirc G (P * n ^ 2) ∧ Pseudorandom (2 ^ E) (1 / 2 ^ E) G

end ManyRounds
