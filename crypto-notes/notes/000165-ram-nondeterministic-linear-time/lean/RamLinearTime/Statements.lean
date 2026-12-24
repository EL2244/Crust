import RamLinearTime.Definitions.InMemory

/-! # What is proved

Nothing is assumed. The numbers are those of the paper. -/

namespace RamLinearTime

open Complexity.WordRAM (Machine)

/-- **The title.** On word RAMs, nondeterministic linear time is stronger than deterministic linear time. -/
def LinearTime : Prop := (DTIME fun n => n) ⊂ NTIME fun n => n

/-- **Theorem 1.1.** There is a language that is accepted by a nondeterministic word RAM in time `O(n)`, and is not decided by any
deterministic word RAM in time `o(n √(log* n))`. -/
def Separation : Prop := ∃ L ∈ NTIME fun n => n, ¬ Easy L

/-- **Theorem 1.1, spelled out.** For each deterministic machine there are `ε > 0` and infinitely many `n` such that, on some input
of length `n`, the machine does not give the right answer in fewer than `ε n √(log* n)` steps. (The paper says this only of
machines that are always right.) -/
def WorstCase : Prop :=
  ∃ L ∈ NTIME fun n => n, ∀ M : Machine, ∃ ε : ℝ, 0 < ε ∧ ∀ n₀ : ℕ, ∃ x : Input, n₀ ≤ x.length ∧
    ∀ t : ℕ, M.Outputs x.entries (verdict (x ∈ L)) t → ε * (x.length * √(logStar x.length)) ≤ t

/-- **Corollary 1.2.** `DLIN` is a proper subset of `NLIN`. No `NLIN`-hard language is decided by a deterministic word RAM in time
`o(n √(log* n))`. -/
def GrandjeanSeparation : Prop := DLIN ⊂ NLIN ∧ ∀ L, NLINHard L → ¬ Easy L

/-- **A natural problem** (Section 1). The language of Theorem 1.1 can be taken to be the reduction of incompletely specified
automata. The paper deduces the lower bound from a theorem of Grandjean, which is not assumed here. -/
def NaturalProblem : Prop := AutomatonReduction ∈ (NTIME fun n => n) ∧ ¬ Easy AutomatonReduction

/-- **Theorem 1.3.** With two quantifiers, a deterministic computation of `t` steps can be shortened by a factor of order `log* t`.

The verifier `V` has random access to `n`, `t`, the input `x`, a certificate `y` of `m = ⌈C t / log* t⌉` words and the name `u` of a
test. Its word length `w` is determined by `x` alone. It always accepts or rejects within `K m` steps, which may be fewer than `n`,
and `M` accepts `x` within `t` steps if and only if some certificate passes every test. Here `t` need not be a power of two. -/
def Speedup : Prop :=
  ∀ (M : Machine) (d : ℕ), ∃ (V : Machine) (C K : ℕ), ∀ (x : Input) (t : ℕ), x.length ≤ t → t ≤ x.length ^ d →
    let m := ⌈(C * t / logStar t : ℝ)⌉₊
    let w := V.wordLength x.entries
    let Says (y : List ℕ) (u answer : ℕ) := V.program.Outputs w ([x.length, t] ++ x.entries ++ y ++ [u]) [] [answer] (K * m)
    (∀ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, Says y u 1 ∨ Says y u 0) ∧
    (M.Outputs x.entries [1] t ↔ ∃ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, Says y u 1)

/-- **Section 8.** The two kinds of machine compared. Lemma 8.2 is the inclusion `NTIME(n) ⊆ NLIN`. Its converse is not in the paper,
and shows that our `NLIN` is not too large. -/
def ModelsCompared : Prop := DLIN ⊆ (DTIME fun n => n) ∧ NLIN = NTIME fun n => n

/-- **Definition 4.1.** The machine that finds its input in memory has the same classes as the library's. So all the statements about
classes hold for it word for word. -/
def ConventionsCompared : Prop :=
  (InMemory.DTIME fun n => n) = (DTIME fun n => n) ∧ (InMemory.NTIME fun n => n) = (NTIME fun n => n) ∧ ∀ L, InMemory.Easy L ↔ Easy L

/-- **Theorem 1.3 for the machine of Definition 4.1.** The verifier starts with `n`, `t` and `u` in its first registers, and with `x`
followed by `y` in its memory. -/
def InMemorySpeedup : Prop :=
  ∀ (M : InMemory.Machine) (d : ℕ), (∀ r, .guess r ∉ M.program) → ∃ (V : InMemory.Machine) (C K : ℕ), (∀ r, .guess r ∉ V.program) ∧
    ∀ (x : Input) (t : ℕ), x.length ≤ t → t ≤ x.length ^ d →
      let m := ⌈(C * t / logStar t : ℝ)⌉₊
      let w := (V.factor + 1) * (x.length.log2 + 1)
      let after (y : List ℕ) (u : ℕ) := V.program.fetch (V.program.runOn w x [t, u] y (K * m))
      (∀ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, after y u ∈ [.accept, .reject]) ∧
      (M.after x [] t = .accept ↔ ∃ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, after y u = .accept)

/-- **Remark 8.3, on reductions.** Corollary 1.2 holds for reductions by word RAMs. These include the reductions of Definition 8.1, and
under them the reduction of automata is hard. -/
def WordRAMReductions : Prop :=
  (∀ L', (∀ L ∈ NLIN, ReducesOnWordRAM L L') → ¬ Easy L') ∧ (∀ L L', LinearlyReduces L L' → ReducesOnWordRAM L L') ∧
    ∀ L ∈ NLIN, ReducesOnWordRAM L AutomatonReduction

/-- **Remark 8.3, on `NLIN`.** The class is the same if guesses are `O(n)` and all computations have to be bounded. -/
def AllComputationsBounded : Prop := StrictNLIN = NLIN

end RamLinearTime
