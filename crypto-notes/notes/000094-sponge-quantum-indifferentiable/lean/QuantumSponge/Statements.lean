import QuantumSponge.Definitions.Constructions
import QuantumSponge.Definitions.Games
import QuantumSponge.Definitions.Circuits

/-! # The sponge is a random oracle up to the quantum collision attack

`Indifferentiable` says that one simulator, with the given number of hash queries for each call, keeps the advantage of every
distinguisher of cost `q` at most 15 q √((q + 4) / 2^capacity). Its first argument says how the primitive is queried: `bothWays`
for a permutation and its inverse, and `id` for a function. -/

noncomputable section
namespace QuantumSponge
open Shared.Quantum Finset

/-! ## The sponge -/

/-- **Theorem 1.1 (10.4).** The sponge over a random permutation is indifferentiable from a random oracle, for every
sponge-compliant padding rule and every output length. -/
def SpongeIsIndifferentiable : Prop :=
  ∀ (r c : ℕ) (iv : Word (r + c)) (pad : List Bit → List (Word r)) (d : ℕ∞), 8 ≤ r → SpongeCompliant pad →
    Indifferentiable bothWays (permutationSponge iv pad d) (capacity := c) (queries := 3)

/-- **Table 1.** The rates and capacities of SHA-3 and Ascon, each with the binary logarithm of a cost up to which the advantage is
at most 1/2. -/
def Table : Prop :=
  ∀ (r c : ℕ) (bits : ℝ), (r, c, bits) ∈
      [(1344, 256, 82.0), (1152, 448, 146.0), (1088, 512, 167.3), (832, 768, 252.7), (576, 1024, 338.0), (64, 256, 82.0)] →
    ∀ (iv : Word (r + c)) (pad : List Bit → List (Word r)) (d : ℕ∞), SpongeCompliant pad →
    let C := permutationSponge iv pad d
    ∃ S : Simulator _ C.length, (∀ t, S.queries t ≤ 3) ∧
      ∀ D, D.cost 1 C.cost ≤ (2 : ℝ) ^ bits → |pReal C (.oracle bothWays) D - pIdeal S D| ≤ 1 / 2

/-- **Proposition 10.6.** At a cost of about 2^(c/3), a collision attack defeats every simulator that makes at most `n` hash
queries in each of the calls that occur. The padding appends at most 2r bits that depend only on the message's length. -/
def Tightness : Prop :=
  ∀ (r c : ℕ) (iv : Word (r + c)) (suffix : ℕ → List Bit) (d : ℕ∞) (n : ℕ),
    1 ≤ r → 1 ≤ d → 1 ≤ n → (∀ m, (suffix m).length ≤ 2 * r) →
    let C := permutationSponge iv (fun M => blocks r (M ++ suffix M.length)) d
    ∃ D : HashDistinguisher ((Bool × Word (r + c)) × Word (r + c)) (List Bit),
      D.cost 1 C.cost ≤ 2 * 10 ^ 6 * (1 + c / r) * ((2 : ℝ) ^ (c / 3 : ℝ) + Real.log (2 * n) ^ 2) ∧
      ∀ S : Simulator _ C.length, (∀ t < D.cost 1 (fun _ => 0), S.queries t ≤ n) →
        1 / 16 ≤ pReal C (.oracle bothWays) D - pIdeal S D

/-- **Theorem 7.4.** Without padding, the ideal object is a uniform function `f` on a finite tree of nonempty paths, and its real
counterpart gives the outer part of the state to which a path leads. A query may read the values all along a path. -/
def ConstructionQueries : Prop :=
  ∀ (r c : ℕ) (iv : Word (r + c)) (paths : Finset (List (Word r))), 8 ≤ r → [] ∉ paths →
    (∀ p m, p ++ [m] ∈ paths → p = [] ∨ p ∈ paths) →
    ∃ S : Party (paths → Word r) ((Bool × Word (r + c)) × Word (r + c)),
      (∀ t, UsesQueries (fun f => either (1 : Op Unit) (standardOracle f)) (S.call · t) 3) ∧
      ∀ (q : ℕ) (D : Distinguisher _ (ConstructionQuery.Register (paths := paths) (b := r)) Unit), D.cost 1 (·.cost) ≤ q → WithinBounds c q
        ((unif (Equiv.Perm (Word (r + c)))).ex fun φ =>
          D.acceptance (.oracle bothWays) φ (·.op fun p i => (absorb φ iv p.val).bit i))
        ((unif (paths → Word r)).ex fun f => D.acceptance S f (·.op f))

/-- With standard queries, one simulator serves the paths of all lengths. The messages are the nonempty paths, and the hash is the outer
part of the last state. -/
def WithoutPadding : Prop :=
  ∀ (r c : ℕ) (iv : Word (r + c)), 8 ≤ r →
    Indifferentiable bothWays (permutationSponge iv (fun p : {p : List (Word r) // p ≠ []} => p.val) r) (capacity := c) (queries := 3)

/-- The condition r ≥ 8 only keeps the constants small. Any rate will do, at the price of seven bits of the capacity. -/
def EveryRate : Prop :=
  ∀ (r c : ℕ) (iv : Word (r + (c + 7))) (pad : List Bit → List (Word r)) (d : ℕ∞), 1 ≤ r → SpongeCompliant pad →
    Indifferentiable bothWays (permutationSponge iv pad d) (capacity := c) (queries := 3)

/-! ## Functions that share a permutation -/

/-- **Corollary 10.7.** The sponges of all rates up to `r`, with the padding 10*1, are jointly indifferentiable from independent
random oracles. -/
def MultiRate : Prop :=
  ∀ (r c : ℕ) (iv : Word (r + c)), 8 ≤ r →
    Indifferentiable bothWays (.family fun r' : Icc 1 r => permutationSponge iv (pad101 r') ⊤) (capacity := c) (queries := 3)

/-- So are the functions of SHA-3, with the bound for the smallest capacity among those in use. -/
def SHA3Family : Prop :=
  ∀ inUse : Finset SHA3, ∀ f ∈ inUse, (∀ g ∈ inUse, f.capacity ≤ g.capacity) →
    Indifferentiable bothWays (.family fun g : inUse => g.val.mode) (capacity := f.capacity) (queries := 3)

/-- So is any family of such sponges in which those of the same rate encode their messages differently, as cSHAKE does on strings of
bits and TurboSHAKE on strings of bytes. -/
def EncodedFamily : Prop :=
  ∀ (ι Msg : Type) [DecidableEq ι] [DecidableEq Msg] (r c : ℕ) (iv : Word (r + c)) (rate : ι → ℕ) (encode : ι → Msg → List Bit)
    (d : ι → ℕ∞), 8 ≤ r → (∀ i, rate i ∈ Icc 1 r) → (∀ i j M M', rate i = rate j → encode i M = encode j M' → i = j ∧ M = M') →
    Indifferentiable bothWays (.family fun i => permutationSponge iv (fun M => pad101 (rate i) (encode i M)) (d i))
      (capacity := c) (queries := 3)

/-- So are sponges of one rate that begin by absorbing fixed blocks, none of these beginnings being a prefix of another. Ascon's hash
functions begin with different constants, and Ascon-CXOF128 goes on with the length of its customization string and the string. -/
def AsconFamily : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (r c : ℕ) (iv : Word (r + c)) (start : ι → List (Word r)) (pad : ι → List Bit → List (Word r))
    (d : ι → ℕ∞), 8 ≤ r → (∀ i j, start i <+: start j → i = j) → (∀ i, SpongeCompliant (pad i)) →
    Indifferentiable bothWays (.family fun i => permutationSponge iv (fun M => start i ++ pad i M) (d i)) (capacity := c) (queries := 3)

/-! ## Constructions over a random function (Theorem 11.2) -/

/-- **Theorem 11.2.** The ideal object `C.output s`, for uniform `s`, is uniform among the functions with values of the right lengths. -/
def IteratedConstructions : Prop :=
  ∀ (Block Ω : Type) [Fintype Block] [DecidableEq Block] [Fintype Ω] [DecidableEq Ω] (r c n : ℕ) (C : Iterated Block Ω r c),
    n = 3 ∨ n = 1 ∧ C.IgnoresOuter →
    ∃ S : Party (C.paths → Word (r + c)) (Ω × Word (r + c)),
      (∀ t, UsesQueries (fun s => either (1 : Op Unit) (standardOracle (C.output s))) (S.call · t) n) ∧
      ∀ (q : ℕ) (D : Distinguisher _ (ConstructionQuery.Register (paths := C.paths) (b := r + c)) Unit), D.cost 1 (·.cost) ≤ q →
        WithinBounds c q ((unif (Ω → Word (r + c))).ex fun φ => D.acceptance (.oracle id) φ (·.op (C.output (C.state φ))))
          ((unif (C.paths → Word (r + c))).ex fun s => D.acceptance S s (·.op (C.output s)))

/-- The sponge with a random function in the place of the permutation. -/
def SpongeOverFunction : Prop :=
  ∀ (r c : ℕ) (iv : Word (r + c)) (pad : List Bit → List (Word r)) (d : ℕ∞), 1 ≤ r → SpongeCompliant pad →
    Indifferentiable id (sponge id iv pad d) (capacity := c) (queries := 3)

/-- Here `c` is the number of bits chopped off the last chaining value. -/
def ChoppedMerkleDamgard : Prop :=
  ∀ (Block : Type) [Fintype Block] [DecidableEq Block] (r c : ℕ) (iv : Word (r + c)) (pad : List Bit → List Block),
    (∀ M, pad M ≠ []) → pad.Injective → Indifferentiable id (merkleDamgard iv pad r) (capacity := c) (queries := 3)

/-- Here `c` is the length of the chaining value, all of which is output. -/
def PrefixFreeMerkleDamgard : Prop :=
  ∀ (Msg Block : Type) [DecidableEq Msg] [Fintype Block] [DecidableEq Block] (c : ℕ) (iv : Word c) (pad : Msg → List Block),
    (∀ M, pad M ≠ []) → (∀ M M', pad M <+: pad M' → M = M') →
    Indifferentiable id (merkleDamgard iv pad c) (capacity := c) (queries := 1)

/-! ## Using the theorem -/

/-- **Corollary 10.5**, for any of the constructions above. An adversary with `T` queries to the primitive gives one with `n T`
queries to a random oracle that does about as well in every single-stage game. -/
def Composition : Prop :=
  ∀ (Φ Z Msg Q : Type) [Finite Φ] [Nonempty Φ] [Fintype Z] [DecidableEq Z] [DecidableEq Msg] [Fintype Q] [DecidableEq Q]
    (b c n : ℕ) (answer : Φ → Z → Word b) (C : Mode Φ Msg), Indifferentiable answer C c n →
    ∀ (A : Adversary Q (Z × Word b)) (T : ℕ), A.queries ≤ T →
    ∃ (requests : Finset (Msg × ℕ)) (B : Adversary Q (HashRegister requests)), B.queries ≤ n * T ∧ C.cost requests ≤ T ∧
      ∀ (q : ℕ) (game : HashDistinguisher Q Msg), game.cost 0 C.cost ≤ q → WithinBounds c (T + q)
        ((unif Φ).ex fun φ => game.success (hashQuery C.length (C.hash φ)) A (standardOracle (answer φ)))
        (∫ H, game.success (hashQuery C.length H) B (hashQuery C.length H requests) ∂randomOracle Msg)

/-- What the conclusion of `Composition` says about a search game, in which `p'` is small: the square root disappears. -/
def SearchGames : Prop :=
  ∀ (c q : ℕ) (p p' : ℝ), 0 ≤ p' → WithinBounds c q p p' → p ≤ 2 * p' + 288 * q ^ 2 * (q + 4) / 2 ^ c

/-! ## The simulator's time, in gates -/

/-- **Proposition 8.2, for the padded sponge (Lemma 10.2).** The simulator's memory after `t` calls fits into O(t (r + c + log t))
qubits. The next call is a circuit with Õ(t (r + c)) gates, beside those that undo the padding of a few paths. -/
def SimulatorCircuits : Prop :=
  ∃ K : ℕ, ∀ (r c : ℕ) (iv : Word (r + c)) (pad : List Bit → List (Word r)) (d : ℕ∞) (σ : ℕ → ℕ),
    8 ≤ r → SpongeCompliant pad → (∀ ℓ, Unpads pad ℓ (σ ℓ)) →
    ∃ S, Simulates bothWays (permutationSponge iv pad d) S (capacity := c) (queries := 3) ∧
      S.HasCircuits (hashGate d) (queries := 3) (qubits := fun t => K * t * (r + c + Nat.log 2 t))
        (gates := fun t => quasilinear K ((t + 1) * (r + c)) + K * σ (t + 2))

/-- With the usual padding rules, a call has Õ(t (r + c)) gates in all. -/
def EfficientSimulator : Prop :=
  ∃ K : ℕ, ∀ (r c : ℕ) (iv : Word (r + c)) (pad : List Bit → List (Word r)) (d : ℕ∞), 8 ≤ r → UsualPadding pad →
    ∃ S, Simulates bothWays (permutationSponge iv pad d) S (capacity := c) (queries := 3) ∧
      S.HasCircuits (hashGate d) (queries := 3) (qubits := fun t => K * t * (r + c + Nat.log 2 t))
        (gates := fun t => quasilinear K ((t + 1) * (r + c)))

/-- **Corollary 10.5, with gates.** Running the simulator adds Õ(T² (r + c)) gates to an adversary with `T` queries. -/
def EfficientComposition : Prop :=
  ∃ K : ℕ, ∀ (r c : ℕ) (iv : Word (r + c)) (pad : List Bit → List (Word r)) (d : ℕ∞), 8 ≤ r → UsualPadding pad →
    Composes (permutationSponge iv pad d) (hashGate d) (capacity := c) (queries := 3)
      (overhead := fun T => T * quasilinear K (T * (r + c)))

/-- The same for a fixed number of sponges over one permutation, kept apart as in SHA-3 by their rates or by their suffixes. Since a
gate queries only one of them, the total number of queries is multiplied by their number. -/
def EfficientFamily : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ K : ℕ,
    ∀ (r c : ℕ) (iv : Word (r + c)) (rate : ι → ℕ) (suffix : ι → List Bit) (d : ι → ℕ∞), 8 ≤ r →
    (∀ i, rate i ∈ Icc 1 r ∧ (suffix i).length ≤ 8) → (∀ i j, rate i = rate j → suffix i <:+ suffix j → i = j) →
    Composes (.family fun i => permutationSponge iv (fun M => pad101 (rate i) (M ++ suffix i)) (d i)) (familyGate d)
      (capacity := c) (queries := 3 * Fintype.card ι) (overhead := fun T => T * quasilinear K (T * (r + c)))

end QuantumSponge
