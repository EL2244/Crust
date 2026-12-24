import SatTimeSpace.Background.Nondeterminism
import SatTimeSpace.Slowdown.BinarySearch
import SatTimeSpace.LocalReduction
/-!
# The two formulas of a round

That an answer is right can be verified in the time of one case. The local reduction turns the
verification into a formula.
-/
namespace SatTimeSpace.BinarySearch

variable {α : Type} [Enc α] {ok : α → ℕ → Prop}

/-- Guess the counterexample, and verify that it is one. -/
theorem rightAnswer_accepted {x I : α → ℕ} {n : α → ℚ} {Q : α → BitArray → ℕ → Prop}
    (hx : Small x) (hI : PolyTime I)
    (holds : NTime (fun z : α × BitArray × ℕ => ok z.1) (fun z => Q z.1 z.2.1 z.2.2) (n ·.1))
    (fails : NTime (fun z : α × BitArray × ℕ => ok z.1) (fun z => ¬ Q z.1 z.2.1 z.2.2) (n ·.1)) :
    NTime (fun z : (α × ℕ × ℕ × Bool) × BitArray => ok z.1.1)
      (fun z => RightAnswer (x z.1.1) (I z.1.1) (Q z.1.1 z.2) z.1.2.1 z.1.2.2.1 z.1.2.2.2)
      (fun z => n z.1.1) := by
  have failsAtGuess := fails.comp
    (φ := fun w : ((α × ℕ × ℕ × Bool) × BitArray) × ℕ => (w.1.1.1, w.1.2, w.2)) (by pt)
  have failsAtEnd := fails.comp
    (φ := fun w : (α × ℕ × ℕ × Bool) × BitArray => (w.1.1, w.2, w.1.2.2.1)) (by pt)
  have holdsAtEnd := holds.comp
    (φ := fun w : (α × ℕ × ℕ × Bool) × BitArray => (w.1.1, w.2, w.1.2.2.1)) (by pt)
  unfold RightAnswer
  refine NTime.or (NTime.and (NTime.test (by pt)) (NTime.guess_index ?_ (by pt)))
    (NTime.and (NTime.test (by pt)) ?_)
  · exact NTime.and (NTime.test (by pt)) failsAtGuess
  · exact NTime.or (NTime.and (NTime.test (by pt)) (NTime.or (NTime.test (by pt)) holdsAtEnd))
      (NTime.and (NTime.test (by pt)) failsAtEnd)

/-- **Lemma 6.3, as the slowdown uses it.** A property of a parameter `p`, a short string `y` and a
long string `A` that is accepted in nondeterministic time 2^n is the satisfiability of a formula with
about 2^n clauses. Clause `i` is computed from the bit of `A` at `addr (p, y) i`. -/
theorem formulas_of_accepted [Data α] {β : Type} [Enc β] [Data β] {g : α → Tree} {x n B : α → ℕ}
    {P : (α × β) × BitArray → Prop} (hg : PolyTime g) (hx : Small x) (hn : Small n) (hB : Small B)
    (input : (fun p => (x p : ℚ)) ≼ fun p => (n p : ℚ))
    (accepted : NTime (fun z => ok z.1.1) P fun z => (n z.1.1 : ℚ)) :
    ∃ (addr : α × β → ℕ → ℕ) (clause : α × β → ℕ → Bool → Clause) (la : α → ℕ) (K : ℕ),
      PolyTime2 addr ∧ PolyTime3 clause ∧ Small la ∧ (∀ p, la p ≤ n p + K * lg p) ∧
      (∀ p, lg (g p) ≤ la p) ∧
      ∀ (p : α) (y : β) (A : BitArray), A.logLength = x p → sz y ≤ B p →
        (∀ j ≤ K * (n p + lg p), ok p j) →
        (∀ i, (clause (p, y) i (A.bit (addr (p, y) i))).Below (la p)) ∧
        (Satisfiable (fun i => clause (p, y) i (A.bit (addr (p, y) i))) (la p) ↔ P ((p, y), A)) := by
  obtain ⟨table, addr, clause, kFormula, haddr, hclause, reduction⟩ := local_reduction
  -- Each constant k… is the exponent of one of the paper's factors q^O(1).
  obtain ⟨program, kTime, accepts⟩ := accepted
  obtain ⟨kInput, input⟩ := input
  obtain ⟨kAlgorithm, algorithm⟩ := hg.lg_le
  obtain ⟨kArgument, argument⟩ := Poly.lg_le (β := (α × β) × BitArray)
    (B := fun p : α => sz p + B p + x p + 3) (Small.poly (by pt))
  -- The formula describes a path of 2^N steps.
  obtain ⟨N, hN, steps⟩ : ∃ N : α → ℕ, Small N ∧
      ∀ p, N p = n p + (kTime * kArgument + kInput) * lg p :=
    ⟨fun p => n p + (kTime * kArgument + kInput) * lg p, by pt, fun _ => rfl⟩
  let run (s : α × β) : RunDescription := (table program, enc s, ⟨x s.1⟩, ⟨N s.1⟩)
  obtain ⟨kRun, described⟩ := Poly.lg_le (β := RunDescription)
    (B := fun p : α => sz p + B p + x p + N p + (sz (table program) + 4)) (Small.poly (by pt))
  refine ⟨fun s => addr (run s), fun s => clause (run s),
    fun p => N p + (kFormula * kRun + kAlgorithm) * lg p,
    kTime * kArgument + kInput + (kFormula * kRun + kAlgorithm) + kTime,
    by dsimp only [run]; pt, by dsimp only [run]; pt, by pt,
    fun p => by simp only [steps, Nat.add_mul]; omega,
    fun p => by have := algorithm p; simp only [Nat.add_mul]; omega,
    fun p y A length short correct => ?_⟩
  have time := Nat.mul_le_mul_left kTime <| argument p ((p, y), A) <| by
    show sz p + sz y + 1 + (A.logLength + 1) + 1 ≤ _
    omega
  have size := Nat.mul_le_mul_left kFormula <| described p (run (p, y)) <| by
    have : sz p + sz y + 1 = (enc (p, y)).numNodes := Data.sz_eq (p, y)
    show sz (table program) + ((enc (p, y)).numNodes + (x p + N p + 1) + 1) + 1 ≤ _
    omega
  have input : x p ≤ n p + kInput * lg p := by
    have : (x p : ℚ) ≤ n p + kInput * lg p := input p
    exact_mod_cast this
  have steps := steps p
  rw [← Nat.mul_assoc] at time size
  rw [Nat.add_mul] at steps
  obtain ⟨below, complete, sound⟩ := reduction program (enc (p, y)) A (N p) (run (p, y))
    (by rw [length]) (by omega) (N p + (kFormula * kRun + kAlgorithm) * lg p)
    (by rw [Nat.add_mul]; omega)
  obtain ⟨fast, only⟩ := accepts ((p, y), A) (n p) le_rfl fun j hj => correct j <| by
    simp only [Nat.add_mul, Nat.mul_add] at hj ⊢
    omega
  refine ⟨below, fun satisfiable => ?_, fun holds => ?_⟩
  · obtain ⟨output, t, path⟩ := sound satisfiable
    exact only output t path
  · obtain ⟨output, t, within, path⟩ := fast holds
    exact complete ⟨output, t, within.trans (Nat.pow_le_pow_right (by decide) (by omega)), path⟩

end SatTimeSpace.BinarySearch
