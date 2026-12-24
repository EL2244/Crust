import OwnKey.CounterMode.Game
import Shared.Probability.Triangular

/-! # Samples

All that the attack takes from counter mode is a supply of *labels*: blocks of the form pad ⊕ b kᵢ, for bits b of its
own choice. It gets one by asking for an encryption of the key if b = 1, and of zero if b = 0. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography

variable {m n S T Z : ℕ} {ε p : ℝ} {ι : Type} [Fintype ι] {E : Key m n → Str n → Str n}

/-- A sample of type (i, b) is a pair (r, E_k(r) ⊕ b kᵢ) with a uniform r (equation 8.1). -/
def sample (E : Key m n → Str n → Str n) (k : Key m n) (type : Fin m × F2) : Law (Str n × Str n) :=
  law fun r => (r, E k r + type.2 • k type.1)

/-- An adversary that asks for one sample for each element of ι, and then guesses the key. -/
structure SampleAdversary (m n : ℕ) (ι : Type) where
  type : ι → Fin m × F2
  guess : (ι → Str n × Str n) → Key m n

/-- The distribution of its guess, if the key is k. -/
def SampleAdversary.output (E : Key m n → Str n → Str n) (k : Key m n) (A : SampleAdversary m n ι) : Law (Key m n) :=
  (Law.pi fun t => sample E k (A.type t)).map A.guess

/-- Some probabilistic adversary with S samples and S gates finds every key with probability at least p. -/
def SamplesRevealKey (E : Key m n → Str n → Str n) (S : ℕ) (p : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (adversary : Law (SampleAdversary m n ι)), Fintype.card ι ≤ S ∧
    (∀ A ∈ adversary.support, HasCirc A.guess S) ∧ ∀ k, p ≤ (adversary.bind (·.output E k)).pr (· = k)

/-- The block b kᵢ can be encrypted on request. -/
theorem exists_query_for_sample (type : Fin m × F2) : ∃ (q : Query m n) (position : Fin q.length),
    q.size ≤ 1 + n ∧ ∀ k, q.plaintext k position = type.2 • k type.1 := by
  rcases F2.eq_zero_or_one type.2 with coin | coin <;> rw [coin]
  · exact ⟨.message 1 0, (0 : Fin 1), by simp [Query.size], fun _ => (zero_smul ..).symm⟩
  · exact ⟨.key, type.1, Nat.le_add_right .., fun _ => (one_smul ..).symm⟩

/-- The real oracle provides samples: pair that block of the answer with its counter. -/
theorem exists_queries_for_samples (E : Key m n → Str n → Str n) (type : ι → Fin m × F2) :
    ∃ (Q : ι → Query m n) (extract : Answers Q → ι → Str n × Str n),
      ∑ t, (Q t).size ≤ Fintype.card ι * (1 + n) ∧ HasCirc extract (Fintype.card ι * (5 * n)) ∧
      ∀ k, (answersUnder E k Q).map extract = Law.pi fun t => sample E k (type t) := by
  choose Q position cheap plaintext using fun t => exists_query_for_sample (n := n) (type t)
  refine ⟨Q, fun y t => ((y t).1 ⊞ₙ bin n (position t + 1), (y t).2 (position t)),
    ?_, .pi_const fun t => ?_, fun k => ?_⟩
  · simpa using Finset.sum_le_sum (s := .univ) fun t _ => cheap t
  · have answer : IsProj fun y : Answers Q => y t := .apply t
    exact ((hasCirc_addMod answer.fst.wiring (IsProj.const _).wiring).prodMk
      ((IsProj.apply (position t)).comp answer.snd).wiring).mono (by omega)
  · simp only [sample, answersUnder, law_map, counterMode, plaintext]
    rw [← law_pi_eq_pi]
    exact law_comp (law_pi_unif fun t => law_addMod (bin n (position t + 1)))
      fun r t => (r t, E k (r t) + (type t).2 • k (type t).1)

/-- So if counter mode is circular secure, then samples do not reveal the key. -/
theorem CircularSecure.samples_hide_key (secure : CircularSecure E Z ε) (size : HasCirc (Function.uncurry E) T)
    (reveal : SamplesRevealKey E S p) (fits : S * (6 * n + 2) + (T + 8 * n + 1) ≤ Z) : p ≤ ε + 1 / 2 ^ n := by
  obtain ⟨ι, _, adversary, few, small, finds⟩ := reveal
  refine ((unif _).const_le_ex finds).trans ?_
  -- Fix the adversary's coins.
  simp only [Law.pr_bind]
  rw [Law.ex_comm]
  refine adversary.ex_le_const_support fun A possible => ?_
  obtain ⟨Q, extract, queries, extract_size, provides⟩ := exists_queries_for_samples E A.type
  simp only [SampleAdversary.output, ← provides]
  exact secure.key_is_hard_to_find size ((small A possible).comp extract_size)
    (by linarith [Nat.mul_le_mul_right n few])

end OwnKey
