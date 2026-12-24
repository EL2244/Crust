import ManyRounds.Hint.Loop.AllStages
import ManyRounds.Hint.Loop.Planting

/-! # Closing the loop

The sender of a dialogue can't answer his own questions, but the receiver can. So he sends her his side of the dialogue
as a garbled circuit, and lets her run it. It ends by computing the secret and giving her the true one of two strings for
each of its bits. That is an instance of the hint problem, built by someone who doesn't know its hidden bits.

* `Loop.Sharing` and `Loop.InputKeys`: the seeds of the answers yes unlock one key for every answer, yes or no.
* `Loop.Garbling`: so she can run a garbled circuit on the true answers, and on nothing else.
* `Loop.Nesting` and `Loop.AllStages`: the circuit of each stage outputs the garbled circuit of the next. (The paper
  publishes them side by side and passes an encrypted record along. Nesting costs more, but it allows an induction.)
* `Loop.Planting`: a solver for the hint problem now finds the secret. -/

noncomputable section
namespace ManyRounds
open Pke Finset Function Classical

/-- Lemma 9.9. Either there is a hard planted distribution (a `Lock`), or the secret of a dialogue can be found from its
initial data, without anyone to answer the questions. -/
theorem closing_the_loop (R : ℕ) : ∃ c : ℕ, ∀ (Ω I : Type) [Finite Ω] [Nonempty Ω] [Fintype I] (Q : Fin R → Type)
    [∀ j, Fintype (Q j)] (n T Z E : ℕ) (ε : ℝ) (Δ : Dialogue Ω I Q n),
    2 ≤ T → n ≤ T → Fintype.card I ≤ T → (∀ j, Fintype.card (Q j) ≤ T) →
    Δ.Efficient T → Δ.Hides ε → (unif Ω).pr (fun ω => ¬Δ.good ω) ≤ ε → 1 / (T : ℝ) ≤ ε →
    HasGenerators n E → (Z + 1) * T ^ c ≤ 2 ^ E →
    AnyPredicate.Lock (Fintype.card I) (Fin n ⊕ Fin n) (T ^ c) Z ∨
      ∃ A : (I → F2) → I → F2, HasCirc A (Z + T ^ c) ∧
        3 / 4 - c * ε ≤ (unif Ω).pr fun ω => A (Δ.data 0 ω) = Δ.data R ω := by
  refine ⟨6 * Loop.blowup ^ R + (8 * R + 1), fun Ω I _ _ _ Q _ n T Z E ε Δ two hn hI hQ efficient hidden rare floor
    generators level => ?_⟩
  have sound : Loop.Sound Δ T E ε := ⟨two, hn, hI, hQ, efficient, hidden, rare, floor, generators⟩
  have room : Fintype.card I + Z + R * T ^ (6 * Loop.blowup ^ R) ≤ 2 ^ E := by
    have base : T ≤ T ^ (6 * Loop.blowup ^ R) :=
      Nat.le_self_pow (Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _)))) _
    have stages : R + 1 ≤ T ^ (8 * R + 1) := le_trans (by omega) (Nat.lt_pow_self two).le
    rw [pow_add] at level
    generalize T ^ (6 * Loop.blowup ^ R) = S at *
    have := Nat.mul_le_mul_left S stages
    have := Nat.le_mul_of_pos_right Z (Nat.mul_pos (by omega : 0 < S) (by omega : 0 < T ^ (8 * R + 1)))
    linarith
  -- The sender can deliver the true strings from the start, and such a delivery is an instance of the hint problem.
  obtain ⟨X⟩ := Loop.exists_delivery (Λ := Fin n ⊕ Fin n → F2) sound (by simp; omega) (Nat.zero_add R) room
  refine ((X.mono (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)) le_rfl).lock_or_finder rare).imp_right
    fun ⟨A, small, finds⟩ => ⟨A, small, le_trans ?_ finds⟩
  have : 0 ≤ (Loop.blowup : ℝ) ^ R * ε := mul_nonneg (by positivity) (le_trans (by positivity) floor)
  push_cast
  linarith

end ManyRounds
