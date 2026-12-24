import OneQuantumParty.NormalForm.Measurements
import OneQuantumParty.NormalForm.Queries

/-!
# Runs of a protocol between two quantum machines

The probability of an event is symmetric in the two parties and linear in the state of each, and it comes from a
probability distribution on transcripts and keys.
-/

noncomputable section
namespace OneQuantumParty
open Matrix Shared.Quantum NormalForm

def Party.other : Party → Party
  | alice => bob
  | bob => alice

namespace QuantumProtocol
variable {X Y M K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype M] [Fintype K] (P : QuantumProtocol X Y M K) (H : X → Y) (E : Event M K)

/-- The same protocol with the names of the parties exchanged. -/
abbrev swap : QuantumProtocol X Y M K := ⟨P.bob, P.alice, P.messages, fun t => (P.speaker t).other⟩

theorem probFrom_swap (r : ℕ) (t : List M) (ρ σ) :
    P.swap.probFrom H (fun t b a => E t a b) r t σ ρ = P.probFrom H E r t ρ σ := by
  induction r generalizing t ρ σ with
  | zero =>
    rw [probFrom, probFrom, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
  | succ r ih => cases h : P.speaker t <;> simp only [probFrom, h, Party.other, ih]

theorem prob_swap : P.swap.prob H E = P.prob H fun t a b => E t b a := P.probFrom_swap H (fun t a b => E t b a) _ _ _ _

theorem queries_swap : P.swap.queries = P.queries := by
  suffices h : ∀ r t, P.swap.queriesFrom r t = P.queriesFrom r t from h _ _
  intro r t
  induction r generalizing t with
  | zero => exact Nat.add_comm _ _
  | succ r ih => cases h : P.speaker t <;> simp only [queriesFrom, h, Party.other, ih]

/-- There is one computation for each message and one for each key. -/
theorem queries_le {n : ℕ} (few : P.AtMost n) : P.queries ≤ (P.messages + 2) * n := by
  suffices h : ∀ r t, P.queriesFrom r t ≤ (r + 2) * n from h _ _
  intro r t
  induction r generalizing t with
  | zero => exact (Nat.add_le_add (few.1 t).2 (few.2 t).2).trans (by omega)
  | succ r ih =>
    rw [queriesFrom, Nat.add_right_comm, Nat.succ_mul]
    refine Nat.add_le_add (Finset.sup_le fun m _ => ih _) ?_
    cases P.speaker t
    exacts [(few.1 t).1, (few.2 t).1]

open Classical in
/-- After the last message, the probability is a sum over Bob's keys. -/
theorem probFrom_zero (t : List M) (ρ σ) : P.probFrom H E 0 t ρ σ =
    ∑ b, (∑ a, if E t a b then ((P.alice.key t).run (P.alice.query H) a ρ).trace.re else 0) *
      ((P.bob.key t).run (P.bob.query H) b σ).trace.re := by
  rw [probFrom, Finset.sum_comm]
  simp only [Finset.sum_mul, ite_mul, zero_mul]

theorem isLinear_bob (r : ℕ) (t : List M) (ρ) : IsLinearMap ℝ fun σ => P.probFrom H E r t ρ σ := by
  induction r generalizing t ρ with
  | zero =>
    simp only [probFrom_zero]
    exact .sum fun b => (isLinear_mul_trace _).comp_kraus ((isInstrument_run (isChannel_query _ H) _).hasKraus b)
  | succ r ih =>
    cases h : P.speaker t <;> simp only [probFrom, h]
    · exact .sum fun m => ih _ _
    · exact .sum fun m => (ih _ _).comp_kraus ((isInstrument_run (isChannel_query _ H) _).hasKraus m)

theorem isLinear_alice (r : ℕ) (t : List M) (σ) : IsLinearMap ℝ fun ρ => P.probFrom H E r t ρ σ := by
  simpa only [probFrom_swap] using P.swap.isLinear_bob H (fun t b a => E t a b) r t σ

/-- The law of the transcript and the keys, when `r` messages remain after the transcript `t`. -/
def outcome : ℕ → List M → State (Memory X Y P.alice.Work) → State (Memory X Y P.bob.Work) → Law (List M × K × K)
  | r + 1, t, ρ, σ =>
    match P.speaker t with
    | .alice => (measure (isInstrument_run (isChannel_query _ H) (P.alice.message t)) ρ).bind fun z =>
      outcome r (t ++ [z.1]) z.2 σ
    | .bob => (measure (isInstrument_run (isChannel_query _ H) (P.bob.message t)) σ).bind fun z =>
      outcome r (t ++ [z.1]) ρ z.2
  | 0, t, ρ, σ => (measure (isInstrument_run (isChannel_query _ H) (P.bob.key t)) σ).bind fun b =>
    (measure (isInstrument_run (isChannel_query _ H) (P.alice.key t)) ρ).map fun a => (t, a.1, b.1)

theorem length_of_mem_outcome {r : ℕ} {t : List M} {ρ σ z} (possible : z ∈ (P.outcome H r t ρ σ).support) :
    z.1.length = t.length + r := by
  induction r generalizing t ρ σ with
  | zero =>
    obtain ⟨b, -, possible⟩ := Law.mem_support_bind.1 possible
    obtain ⟨a, -, rfl⟩ := Law.mem_support_map.1 possible
    rfl
  | succ r ih =>
    cases h : P.speaker t
    all_goals
      simp only [outcome, h] at possible
      obtain ⟨_, -, possible⟩ := Law.mem_support_bind.1 possible
      rw [ih possible, List.length_append, List.length_singleton]
      omega

theorem pr_outcome (r : ℕ) (t : List M) (ρ σ) :
    ((P.outcome H r t ρ σ).pr fun z => E z.1 z.2.1 z.2.2) = P.probFrom H E r t ρ σ := by
  classical
  induction r generalizing t ρ σ with
  | zero =>
    rw [outcome, Law.pr_bind, probFrom_zero]
    refine ex_measure _ σ (fun b => isLinear_mul_trace _) fun b σ' => ?_
    rw [σ'.2.re_trace, mul_one, Law.pr_map, Law.pr_eq, ex_measure_outcome _ ρ fun a => if E t a b then 1 else 0]
    simp
  | succ r ih =>
    cases h : P.speaker t <;> simp only [outcome, probFrom, h, Law.pr_bind]
    · exact ex_measure _ ρ (fun m => P.isLinear_alice H E r (t ++ [m]) σ) fun m ρ' => ih _ _ _
    · exact ex_measure _ σ (fun m => P.isLinear_bob H E r (t ++ [m]) ρ) fun m σ' => ih _ _ _

/-- For each oracle, the transcript and the keys have a probability distribution. -/
theorem exists_law : ∃ μ : Law (List M × K × K), (∀ z ∈ μ.support, z.1.length = P.messages) ∧
    ∀ E, P.prob H E = μ.pr fun z => E z.1 z.2.1 z.2.2 :=
  ⟨P.outcome H P.messages [] ⟨_, P.alice.start_isDensity⟩ ⟨_, P.bob.start_isDensity⟩,
    fun _ possible => (P.length_of_mem_outcome H possible).trans (zero_add _), fun E => by rw [pr_outcome, prob]⟩

end QuantumProtocol
end OneQuantumParty
