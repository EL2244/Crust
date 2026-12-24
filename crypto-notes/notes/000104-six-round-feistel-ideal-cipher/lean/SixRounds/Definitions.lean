import Shared.Cryptography.Definitions.Indifferentiability
import Shared.Cryptography.Definitions.Algorithms

/-!
# The constructions, and simulators that run in polynomial time

Distinguishers (`QueryAlg`), random oracles, ideal ciphers, simulators and `Indifferentiable` are those of the shared
library. A cipher is an oracle that encrypts `x` on the query `(k, true, x)` and decrypts `y` on the query `(k, false, y)`.
-/

noncomputable section
namespace SixRounds
open Cryptography Complexity

/-! ## The constructions -/

section
variable {K W : Type} [AddGroup W] {r : ℕ}

/-- The Feistel network with `r` rounds. The round `i`, counted from 0, takes the words `(x, y)` to
`(y, x + F (i, k, y))`. -/
def feistel (F : Fin r × K × W → W) : K × Bool × (W × W) → W × W
  | (k, true, block) => Fin.foldl r (fun (x, y) i => (y, x + F (i, k, y))) block
  | (k, false, block) => Fin.foldr r (fun i (y, z) => (z - F (i, k, y), y)) block

omit [AddGroup W] in
/-- The same network with other operations in place of `+`. For a round query `z` with the answer `y`, the permutation `op z y`
takes the place of `x ↦ x + y`. These are quasigroup operations if `y ↦ op z y x` is bijective as well. -/
def quasiFeistel (op : Fin r × K × W → W → Equiv.Perm W) (F : Fin r × K × W → W) : K × Bool × (W × W) → W × W
  | (k, true, block) => Fin.foldl r (fun (x, y) i => (y, op (i, k, y) (F (i, k, y)) x)) block
  | (k, false, block) => Fin.foldr r (fun i (y, z) => ((op (i, k, y) (F (i, k, y))).symm z, y)) block

/-- The Even–Mansour cipher with `r` rounds. It applies `r` permutations in turn, and adds the round keys
`γ 0 k, …, γ r k` before, between and after them. The oracle `P` gives the `i`-th permutation at `(i, true, x)` and its
inverse at `(i, false, y)`. -/
def evenMansour (γ : Fin (r + 1) → K → W) (P : Fin r × Bool × W → W) : K × Bool × W → W
  | (k, true, x) => Fin.foldl r (fun y i => P (i, true, y + γ i.castSucc k)) x + γ (Fin.last r) k
  | (k, false, z) => Fin.foldr r (fun i y => P (i, false, y) - γ i.castSucc k) (z - γ (Fin.last r) k)

end

/-! ## What a simulator has to achieve -/

section
variable {Q R K X : Type} [Finite K] [Finite X]

/-- The simulator `S` shows that the construction `C`, on a primitive with the given law, is indifferentiable from an ideal
cipher: against every distinguisher with `q` queries in all, it makes at most `qS` queries and keeps the advantage at most
`ε`. The library's `Indifferentiable` says that there is such an `S`. -/
def Simulates (S : Simulator Q R (K × Bool × X) X) (C : (Q → R) → K × Bool × X → X) (primitive : Law (Q → R))
    (q qS : ℕ) (ε : ℝ) : Prop :=
  ∀ D : QueryAlg (K × Bool × X ⊕ Q) (X ⊕ R) Bool, D.AtMost q →
    (∀ E ∈ (idealCipher K X).support, ∀ s ∈ S.init.support, S.queries E D s ≤ qS) ∧
      S.advantage C primitive (idealCipher K X) D ≤ ε

end

/-! ## Simulators as programs

The library's simulators have an arbitrary state, so only their queries can be counted. To count time as well, we describe a
simulator in the usual way for an interactive algorithm: by its next move, as a function of everything it has seen. -/

/-- A program for a simulator. What it has seen consists of its coins, the distinguisher's queries to it (the last of which
is to be answered), and its own queries to the cipher with their answers. -/
structure Program (Q R X Y : Type) where
  /-- The number of fair coins. -/
  coins : ℕ
  /-- The number of queries to the cipher after which it asks no more. -/
  budget : ℕ
  /-- Its next query to the cipher, or `none` if it is ready to answer. -/
  ask : Str coins × List Q × List (X × Y) → Option X
  /-- Its answer. -/
  answer : Str coins × List Q × List (X × Y) → R

namespace Program

section
variable {Q R X Y : Type} (σ : Program Q R X Y)

/-- Put the program's queries to the cipher, at most `m` of them, and append them with their answers to `seen`. -/
def consult (ρ : Str σ.coins) (queries : List Q) : (m : ℕ) → (seen : List (X × Y)) → QueryAlg X Y (List (X × Y))
  | 0, seen => .ret seen
  | m + 1, seen =>
    match σ.ask (ρ, queries, seen) with
    | none => .ret seen
    | some x => .ask x fun y => consult ρ queries m (seen ++ [(x, y)])

/-- The simulator that runs the program. -/
def simulator : Simulator Q R X Y where
  State := Str σ.coins × List Q × List (X × Y)
  init := law fun ρ : Str σ.coins => (ρ, [], [])
  step := fun (ρ, queries, seen) z => do
    let seen ← σ.consult ρ (queries ++ [z]) (σ.budget - seen.length) seen
    let view := (ρ, queries ++ [z], seen)
    return (σ.answer view, view)

end

/-- A family of programs, one for each value `a` of the parameters, runs in polynomial time: there are Turing machines that
compute its four parts in polynomial time, given `a`. Numbers are written in unary, so the coins and the budget are
polynomially bounded, and so is the total time that the simulator spends on any `q` queries. -/
structure IsEfficient {α : Type} [Coded α] {Q R X Y : α → Type} [∀ a, Coded (Q a)] [∀ a, Coded (R a)]
    [∀ a, Coded (X a)] [∀ a, Coded (Y a)] (σ : ∀ a, Program (Q a) (R a) (X a) (Y a)) : Prop where
  coins : PolyTime fun a => (σ a).coins
  budget : PolyTime fun a => (σ a).budget
  ask : Efficient fun a => (σ a).ask
  answer : Efficient fun a => (σ a).answer

end Program

/-- A program that simulates `r` Feistel round functions, with keys of `κ` bits and words of `n` bits. -/
abbrev FeistelProgram (r κ n : ℕ) : Type :=
  Program (Fin r × Str κ × Str n) (Str n) (Str κ × Bool × (Str n × Str n)) (Str n × Str n)

/-- A program that simulates the `r` permutations of the Even–Mansour cipher, with keys and words of `n` bits. -/
abbrev EvenMansourProgram (r n : ℕ) : Type := Program (Fin r × Bool × Str n) (Str n) (Str n × Bool × Str n) (Str n)

/-- The parameters that a simulator is given, in unary. Each theorem uses some of them. -/
structure Params where
  /-- The number of bits in a word. -/
  n : ℕ
  /-- The number of bits in a key. -/
  κ : ℕ
  /-- The number of the distinguisher's queries, to all its oracles together. -/
  q : ℕ
  /-- The number of rounds. -/
  r : ℕ
  /-- The free parameter of the birthday bounds. -/
  t : ℕ

instance : Coded Params :=
  .comap (fun p => (p.n, p.κ, p.q, p.r, p.t)) fun p p' h => by cases p; cases p'; simpa using h

/-- The Feistel network with `r` rounds, words of `n` bits and keys of `κ n` bits is *indifferentiable from an ideal cipher*
in the asymptotic sense: for every polynomial number of queries, some simulator that runs in polynomial time makes the
advantage negligible. -/
def MakesIdealCipher (r : ℕ) (κ : ℕ → ℕ) : Prop :=
  ∀ q : Polynomial ℕ, ∃ (σ : ∀ n, FeistelProgram r (κ n) n) (ε : ℕ → ℝ), Program.IsEfficient σ ∧ Negligible ε ∧
    ∀ n, Simulates (σ n).simulator feistel (randomOracle _ _) (q.eval n) (σ n).budget (ε n)

end SixRounds
