import PRFDepth.Definitions
import Shared.Complexity.Definitions.Oracle
/-!
# Constructions and reductions that run in polynomial time

The paper's model leaves computation free, which is right for a lower bound. Of a construction one wants more, so here are
the textbook notions, with Turing machines that have no advice.

From the shared library come `PolyTime` and `OracleAlgorithm`. Such an algorithm puts `rounds` questions to its oracle, one
after another, and `IsPolyTime` says that Turing machines compute their number, each question and the output in polynomial
time. Natural numbers are written in unary. The time is measured against the input and the answers together, which is the usual
notion when the generator's stretch is polynomial. A machine is clocked: whatever the answers are, it keeps to its time, asks
the same number of questions, and asks only well-formed ones. The games are the same as before, and a reduction may still
depend on the adversary's polynomial.
-/
noncomputable section
namespace PRFDepth
open Complexity Cryptography

variable {m : ℕ → ℕ}

/-! ## Constructions -/

/-- The oracle as a map from strings to strings. -/
def Oracle.answer (f : Oracle m) (p : Point) : Point := ⟨m p.1, f p⟩

/-- One machine evaluates `F` in polynomial time and at most `r n` rounds. Each of its questions is a list of calls. -/
def Construction.RunsInPolyTime (F : Construction m) [∀ n, Coded (F.Domain n)] (r : ℕ → ℕ) : Prop :=
  ∃ M : OracleAlgorithm (Σ n, Str (F.keyLength n) × F.Domain n) (List Point) (List Point) Point, M.IsPolyTime ∧
    ∀ n key x, M.rounds ⟨n, key, x⟩ ≤ r n ∧
      ∀ f : Oracle m, M.run (List.map f.answer) ⟨n, key, x⟩ = ⟨F.outputLength n, F.eval n f key x⟩

/-- A function whose keys, inputs and values all have `n` bits. -/
abbrev Construction.function (F : ∀ n, Oracle m → Str n → Str n → Str n) : Construction m :=
  { Domain n := Str n, keyLength n := n, outputLength n := n, eval := F }

/-- A generator from `n` bits to `M n` bits, with no public string. -/
abbrev Construction.generator (M : ℕ → ℕ) (G : ∀ n, Oracle m → Str n → Str (M n)) : Construction m :=
  { Domain _ := Unit, keyLength n := n, outputLength := M, eval n f seed _ := G n f seed }

/-! ## Reductions -/

/-- The oracle and the adversary, as a single oracle. -/
def Game.both (G : Game m) (f : Oracle m) (A : G.Adversary) : Point ⊕ (Σ n, G.Input n) → Point ⊕ (Σ n, G.Output n)
  | .inl p => .inl (f.answer p)
  | .inr ⟨n, x⟩ => .inr ⟨n, A n x⟩

section
variable (G : Game m) [∀ n, Coded (G.Input n)] [∀ n, Coded (G.Output n)]

/-- A probabilistic polynomial-time machine that attacks the generator with the help of an adversary for `G`. It is given the
length `k`, a string of fair coins and the challenge. -/
structure Machine where
  coins : ℕ → ℕ
  algorithm : OracleAlgorithm (ℕ × Point × Point) (Point ⊕ Σ n, G.Input n) (Point ⊕ Σ n, G.Output n) Bool
  coins_polyTime : PolyTime coins
  algorithm_polyTime : algorithm.IsPolyTime

variable {G} in
/-- The advantage at the length `k`, on average over the coins. -/
def Machine.advantage (R : Machine G) (f : Oracle m) (A : G.Adversary) (k : ℕ) : ℝ :=
  (unif (Str (R.coins k))).ex fun coins =>
    (pseudorandomness m).advantage f k fun y => R.algorithm.run (G.both f A) (k, ⟨_, coins⟩, ⟨_, y⟩)

/-- One machine breaks the generator, for every oracle and every adversary that breaks `G` with advantage `1 / n ^ c`. -/
def Game.ReducesInPolyTime (c : ℕ) : Prop := ∃ R : Machine G, ∀ f A, G.Breaks c f A → ¬Negligible (R.advantage f A)

/-- There are an oracle and an adversary that breaks `G` and helps no machine at all. -/
def Game.DefeatsMachines (c : ℕ) : Prop := ∃ f A, G.Breaks c f A ∧ ∀ R : Machine G, Negligible (R.advantage f A)

end

/-! ## Fully black-box constructions -/

/-- From a generator with `m k` output bits there is a fully black-box pseudorandom function with `r n` rounds, whose keys,
inputs and values have `n` bits. Both the function and its reduction run in polynomial time. -/
def PolyTimePRFInRounds (m r : ℕ → ℕ) : Prop :=
  ∃ F, (Construction.function (m := m) F).RunsInPolyTime r ∧
    ∀ c, ((Construction.function F).prfGame (· ^ c)).ReducesInPolyTime c

/-- The same for a weak pseudorandom function. -/
def PolyTimeWeakPRFInRounds (m r : ℕ → ℕ) : Prop :=
  ∃ F, (Construction.function (m := m) F).RunsInPolyTime r ∧
    ∀ c, ((Construction.function F).weakPRFGame (· ^ c)).ReducesInPolyTime c

/-- The same for a generator from `n` bits to `M n` bits. -/
def PolyTimePRGInRounds (m M r : ℕ → ℕ) : Prop :=
  ∃ G, (Construction.generator (m := m) M G).RunsInPolyTime r ∧
    ∀ c, (Construction.generator M G).prgGame.ReducesInPolyTime c

end PRFDepth
