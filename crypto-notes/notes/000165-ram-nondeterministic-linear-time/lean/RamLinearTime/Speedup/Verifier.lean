import RamLinearTime.Replay
import RamLinearTime.Speedup.Tests
import RamLinearTime.Programming.Subroutines
import RamLinearTime.Background.Polynomial

/-!
# The verifier (Section 6)

Run under a clock, the replayer turns any string `y` whatever into a transcript. A test replays two steps and compares their rows. If
all tests pass, the transcript is the true one, however it was obtained. So the XORs and the header need no tests of their own.
-/

namespace RamLinearTime

open Complexity.WordRAM

/-- An automaton from whose state after `t` steps one reads whether `Accepts x t`. It is given the number of words of `M` and the input. -/
structure Follower (M : Machine) (Accepts : Input → ℕ → Prop) where
  automaton : (W : ℕ) → (x : List ℕ) → Automaton
  answer : (W s : ℕ) → ℕ
  /-- The number of words in a state. -/
  size : ℕ
  below : ∀ W x, (automaton W x).Below ((W + 2) ^ size)
  accepts : ∀ x t, Accepts x t ↔
    answer (2 ^ M.wordLength x.entries) ((automaton (2 ^ M.wordLength x.entries) x.entries).state t) = 1 + 1
  steps : ∀ {α : Type} {C : ConstTime α} {W : α → ℕ} {x : α → List ℕ}, C.Num W → C.List x → C.Steps fun a => automaton (W a) (x a)
  num_answer : ∀ {α : Type} {C : ConstTime α} {W s : α → ℕ}, C.Num W → C.Num s → C.Num fun a => answer (W a) (s a)

attribute [const_time_rule] Follower.steps Follower.num_answer

/-- The deterministic computation of `M`. -/
def follower (M : Machine) : Follower M fun x t => M.Outputs x.entries [1] t where
  automaton W x := (simulation M.program).automaton W x fun _ => 0
  answer := (simulation M.program).answer
  size := (simulation M.program).size
  below _ _ := Simulation.below ..
  accepts _ _ := Simulation.deterministic ..
  steps hW hx := Simulation.steps _ hW hx fun _ _ => ConstTime.const _ 0
  num_answer := Simulation.num_answer _

variable {M : Machine} {Accepts : Input → ℕ → Prop}

/-- The computation with stamps. The list `z` holds the number of words, the number of steps and the input. -/
def Follower.stamped (S : Follower M Accepts) (z : List ℕ) : Automaton :=
  (S.automaton (z.getD 0 0) (z.drop 2)).stamped ((z.getD 0 0 + 2) ^ S.size) (z.getD 1 0)

/-- The parts of a verifier: the automaton that stands for the machine, and a replayer for it. -/
structure Verifier (M : Machine) (Accepts : Input → ℕ → Prop) extends Follower M Accepts where
  replayer : Program
  C : ℕ
  replays : ∀ (z : List ℕ) (t m N : ℕ), 2 ≤ t → C * t ≤ m * logStar t → scale z + t + m ≤ N → (toFollower.stamped z).Below N →
    ∃ y ∈ strings (N ^ C) m, ∀ w, N ^ C ≤ 2 ^ w → ∀ i ≤ t,
      replayer.Outputs w (i :: join y z) [] [(toFollower.stamped z).state i + N * (toFollower.stamped z).found i] (C * m)

theorem Follower.nonempty_verifier (S : Follower M Accepts) : Nonempty (Verifier M Accepts) := by
  obtain ⟨replayer, C, replays⟩ := exists_replayer (A := S.stamped) (by unfold Uniform Follower.stamped; const_time)
  exact ⟨S, replayer, C, replays⟩

namespace Verifier

variable (V : Verifier M Accepts) (x : Input) (t : ℕ)

/-- The computation of `M` on `x`. -/
def computation : Automaton := V.automaton (2 ^ M.wordLength x.entries) x.entries

/-- A bound on its states and values. -/
def values : ℕ := (2 ^ M.wordLength x.entries + 2) ^ V.size

/-- A bound on all that the replayer is concerned with, when the certificate has `m` words. -/
def bound (m : ℕ) : ℕ := V.values x + V.values x * t + (2 ^ M.wordLength x.entries + x.length + 2 * t + m + 2)

/-- Row `i` of the transcript for which the certificate `y` stands. -/
def row (y : List ℕ) (i : ℕ) : Row :=
  let N := V.bound x t y.length
  let r := result V.replayer ((N ^ V.C).log2 + 1) (i :: join y (2 ^ M.wordLength x.entries :: t :: x.entries)) (V.C * y.length) - 1
  ⟨r % N, r / N % V.values x, r / N / V.values x⟩

/-- The test with the name `u` compares two rows, and checks that the last row accepts. -/
def Test (y : List ℕ) (u : ℕ) : Prop :=
  let i := u % (t + 1)
  let j := u / (t + 1) % (t + 1)
  (V.computation x).PairTest i j (V.row x t y i) (V.row x t y j) ∧ V.answer (2 ^ M.wordLength x.entries) (V.row x t y t).state = 1 + 1

variable {x t}

/-- **Soundness** (Lemma 6.5). -/
theorem accepts_of_tests {y : List ℕ} (h : ∀ u < (t + 1) * (t + 1), V.Test x t y u) : Accepts x t := by
  have passes : (V.computation x).Passes (V.row x t y) t := fun i hi j hj => by
    rw [← Nat.lt_add_one_iff] at hi hj
    have test := (h (i + (t + 1) * j) (Nat.add_mul_lt_mul_of_lt_of_lt hi hj)).1
    rwa [two_digits_mod hi, two_digits_div hi, Nat.mod_eq_of_lt hj] at test
  have accepts := (h 0 (by positivity)).2
  rw [passes.eq_state] at accepts
  exact (V.accepts ..).2 accepts

/-- Some short certificate stands for the honest transcript. -/
theorem exists_honest {m : ℕ} (two : 2 ≤ t) (long : V.C * t ≤ m * logStar t) :
    ∃ y ∈ strings (V.bound x t m ^ V.C) m, ∀ i ≤ t, V.row x t y i = (V.computation x).honestRow (V.values x) t i := by
  let z := 2 ^ M.wordLength x.entries :: t :: x.entries
  have below : (V.stamped z).Below (V.bound x t m) := ((V.below ..).stamped t).mono (Nat.le_add_right ..)
  obtain ⟨y, ⟨rfl, small⟩, replays⟩ := V.replays z t m _ two long (by
    have := scale_cons_le (2 ^ M.wordLength x.entries) (t :: x.entries)
    have := x.scale_eq ▸ scale_cons_le t x.entries
    simp only [bound, z]
    omega) below
  refine ⟨y, ⟨rfl, small⟩, fun i le => ?_⟩
  rw [row, result_eq_succ.2 (replays _ Nat.lt_log2_self.le i le), Nat.add_sub_cancel, two_digits_mod (below.state i),
    two_digits_div (below.state i)]
  rfl

/-- **Completeness** (Lemma 6.4). -/
theorem exists_certificate {m : ℕ} (two : 2 ≤ t) (long : V.C * t ≤ m * logStar t) (h : Accepts x t) :
    ∃ y ∈ strings (V.bound x t m ^ V.C) m, ∀ u, V.Test x t y u := by
  obtain ⟨y, mem, honest⟩ := V.exists_honest (x := x) two long
  have passes : (V.computation x).Passes (V.row x t y) t := fun i hi j hj =>
    honest i hi ▸ honest j hj ▸ (V.below ..).passes_honestRow t i hi j hj
  refine ⟨y, mem, fun u => ⟨passes _ (Nat.le_of_lt_succ (Nat.mod_lt _ t.succ_pos)) _ (Nat.le_of_lt_succ (Nat.mod_lt _ t.succ_pos)), ?_⟩⟩
  rw [passes.eq_state]
  exact (V.accepts ..).1 h

/-- **A test takes time linear in the length of the certificate.** -/
theorem decided_test {α : Type} {input y : α → List ℕ} {x : α → Input} {t u T : α → ℕ} (hx : Listed input T fun a => (x a).entries)
    (ht : Computed input T t) (hy : Listed input T y) (hu : Computed input T u) (time : ∀ a, (y a).length ≤ T a) :
    Decided input T fun a => V.Test (x a) (t a) (y a) (u a) := by
  have words := Computed.words (x := x) hx.length M
  have values : Computed input T fun a => V.values (x a) := by unfold values; const_time
  have bound : Computed input T fun a => V.bound (x a) (t a) (y a).length := by unfold bound; const_time
  have row (i : α → ℕ) (hi : Computed input T i) : (within input T).Row fun q => V.row (x q.1) (t q.1) (y q.1) (i q.1) := by
    have replay := computed_result (input := input) (T := T) V.replayer (w := fun a => (V.bound (x a) (t a) (y a).length ^ V.C).log2 + 1)
      (z := fun a => i a :: join (y a) (2 ^ M.wordLength (x a).entries :: t a :: (x a).entries)) (τ := fun a => V.C * (y a).length)
      ((Computed.two_pow_log2 (f := fun a => V.bound (x a) (t a) (y a).length ^ V.C) (by const_time)).mul (ConstTime.const _ 2))
      (by const_time) (by const_time) ⟨V.C, fun a => Nat.mul_le_mul_left _ ((time a).trans (Nat.le_succ _))⟩
    constructor <;> dsimp only [Verifier.row] <;> const_time
  have first := row (fun a => u a % (t a + 1)) (by const_time)
  have second := row (fun a => u a / (t a + 1) % (t a + 1)) (by const_time)
  have last := row t ht
  clear row
  dsimp only [Test, computation]
  const_time

end Verifier

end RamLinearTime
