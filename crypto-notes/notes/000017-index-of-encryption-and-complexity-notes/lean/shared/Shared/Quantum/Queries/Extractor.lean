import Shared.Quantum.Queries.Puncturing
import Shared.Quantum.Algorithms.Composition

/-! # The extractor of one-way to hiding

It runs the algorithm up to a uniformly chosen query, and measures that query. -/

noncomputable section
namespace Shared.Quantum
open Finset
variable {Q Out I : Type} [Fintype Q] [DecidableEq Q]

/-- `A`, stopped just before query number `t`, which is measured and returned. -/
def QueryAlgorithm.measureQuery (A : QueryAlgorithm Q Out) (t : ℕ) : QueryAlgorithm Q Q :=
  { A with queries := t, output := Prod.fst }

theorem QueryAlgorithm.prob_measureQuery (A : QueryAlgorithm Q Out) (t : ℕ) (O : Op Q) (S : Q → Prop) :
    (A.measureQuery t).prob O S = outcomeProb (A.state O t) fun z => S z.1 := rfl

/-- One algorithm, with fewer queries than `A`, has the output probabilities `A.guessProb O` for every oracle. -/
theorem QueryAlgorithm.exists_extractor (A : QueryAlgorithm Q Out) (pos : 0 < A.queries) :
    ∃ B : QueryAlgorithm Q Q, B.queries < A.queries ∧ ∀ O, IsUnitary O → ∀ S, B.prob O S = A.guessProb O S := by
  let O : {O : Op Q // IsUnitary O} → Op Q := Subtype.val
  have hO (k) : IsUnitary (O k) := k.2
  have some : (range A.queries).Nonempty := ⟨0, mem_range.2 pos⟩
  have stopped (t : ℕ) (ht : t ∈ (unifOn (range A.queries) some).support) :
      HasQueryAlgorithm O (fun k => (A.measureQuery t).law (O k) (hO k)) (A.queries - 1) := by
    rw [support_unifOn, mem_range] at ht
    exact ((A.measureQuery t).hasQueryAlgorithm hO).mono (show t ≤ A.queries - 1 from Nat.le_sub_one_of_lt ht)
  obtain ⟨B, hB, eq⟩ := HasQueryAlgorithm.mix (f := fun k t => (A.measureQuery t).law (O k) (hO k)) hO _ stopped
  refine ⟨B, hB.trans_lt (Nat.sub_lt pos Nat.one_pos), fun U unitary S => ?_⟩
  have := eq ⟨U, unitary⟩ S
  rw [Law.pr_bind, ex_unifOn, card_range] at this
  rw [guessProb, queryWeight]
  simpa only [QueryAlgorithm.pr_law, prob_measureQuery] using this

/-- **One-way to hiding**, as a reduction. The extractor `B` receives the input of `A` and the first oracle, and does not depend
on the experiment. -/
theorem exists_extractor_oneWayToHiding (A : I → QueryAlgorithm Q Out) {q : ℕ} (hq : ∀ i, (A i).queries ≤ q) :
    ∃ B : I → QueryAlgorithm Q Q, (∀ i, (B i).queries ≤ q) ∧
      ∀ {Ω : Type} (μ : Law Ω) (input : Ω → I) (O O' : Ω → Op Q) (S : Ω → Q → Prop) (E : Ω → Out → Prop),
        (∀ ω, IsUnitary (O ω)) → (∀ ω, IsUnitary (O' ω)) → (∀ ω, AgreeOff (O ω) (O' ω) (S ω)) →
        let left := μ.ex fun ω => (A (input ω)).prob (O ω) (E ω)
        let right := μ.ex fun ω => (A (input ω)).prob (O' ω) (E ω)
        let guess := μ.ex fun ω => (B (input ω)).prob (O ω) (S ω)
        |left - right| ≤ 2 * q * √guess ∧ |√left - √right| ≤ 2 * q * √guess := by
  have each (i : I) :
      ∃ B : QueryAlgorithm Q Q, B.queries ≤ q ∧ ∀ O, IsUnitary O → ∀ S, (A i).guessProb O S ≤ B.prob O S := by
    rcases (A i).queries.eq_zero_or_pos with zero | pos
    · refine ⟨(A i).measureQuery 0, q.zero_le, fun O _ S => ?_⟩
      rw [QueryAlgorithm.guessProb, zero, Nat.cast_zero, div_zero]
      exact QueryAlgorithm.prob_nonneg _ O S
    · obtain ⟨B, hB, eq⟩ := (A i).exists_extractor pos
      exact ⟨B, hB.le.trans (hq i), fun O hO S => (eq O hO S).ge⟩
  choose B hB catches using each
  refine ⟨B, hB, fun μ input O O' S E hO hO' h => ?_⟩
  have guess := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (μ.ex_mono fun ω => catches (input ω) (O ω) (hO ω) (S ω)))
    (show (0 : ℝ) ≤ 2 * q by positivity)
  exact ⟨(oneWayToHiding μ (fun ω => A (input ω)) (fun _ => hq _) hO hO' h E).trans guess,
    (oneWayToHiding_sqrt μ (fun ω => A (input ω)) (fun _ => hq _) hO hO' h E).trans guess⟩

end Shared.Quantum
