import ThreeXors.Background.Circuits.GeneratorWithPublicCoins
import ThreeXors.Background.Garbling.MaskedGateRows
import ThreeXors.Statements.LocalGenerators
import ThreeXors.ThreeObjects.HintProblem.GeneralizedHintProblem
import ThreeXors.ThreeObjects.InvertingToDistinguishing.PredictorsAndVotes
import Foundations.Prob.Characters

/-! # Random local functions: the definitions and statements of Sections 15 and 16.1

A key is a function on the 2^u positions, a hyperedge is a tuple of k positions, and its output is the predicate P of
the key bits there. This file defines one-wayness (`Inv`) and pseudorandomness (`PseudorandomOutputs`) at one key
length, describes the inverter that is built around a distinguisher (`candidateOfBatch`), and states the steps that the
other files prove.

Theorem 15.3 (`OneWayGivesPseudorandomSums`) has two halves. If the function is one-way, no short list computed from
sorted samples is likely to contain the key (`SortingByBlocks`). But a distinguisher for sums of outputs would give such
a list (`HiddenKeyGivesPseudorandomSums`): it predicts a sum, hence a single output, and then the samples vote on the
bits of the key (`VotesRecoverKey`).

Theorem 16.1 (`HintHardAtFixedSizes`) sorts the samples in another way (`SortingByOnePosition`), makes labels from them
(`NeighborsGiveLabels`), amplifies to one hard bit (`LabelsGiveHardBit`), and lengthens the labels with a generator
(`OutputsGiveStrongGenerator`).

Throughout, 2^τ is a common bound on the sizes involved, so 2^(c τ + c) stands for a polynomial in them. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace AnyPredicate
open Pke KeySearch Finset Classical Pke.Keys
open Prediction (sg HybridCoins SummandCoins hybridPredictor summandPredictor)
variable {u j k : ℕ}

/-! ## One-wayness and pseudorandomness -/

/-- A hyperedge: the k positions, not necessarily distinct, that one output reads in a key of 2^u bits. -/
abbrev Hyperedge (u k : ℕ) : Type := Fin k → V u

/-- Goldreich's function (Definition 15.1): the outputs under the key x at the M hyperedges of the hypergraph z. The
output at a hyperedge a is `edgeOutput P x a`, the predicate P of the key bits x (a i). -/
def labs (P : V k → F2) (x : Key u) {M : ℕ} (z : Fin M → Hyperedge u k) : V M := fun i => edgeOutput P x (z i)

/-- One-wayness, the paper's OW(P; u, M; S): given a uniform hypergraph and its M outputs under a uniform key of 2^u
bits, a circuit of size S finds a key with these outputs with probability at most 1/2. -/
def Inv (P : V k → F2) (u M S : ℕ) : Prop := ∀ A : (Fin M → Hyperedge u k) × V M → Key u, HasCirc A S →
  ((unif ((Fin M → Hyperedge u k) × Key u)).pr fun ω => labs P (A (ω.1, labs P ω.2 ω.1)) ω.1 = labs P ω.2 ω.1) ≤ 1 / 2

/-- Pseudorandomness, the paper's PRG(P; u, M; s, ε): circuits of size s distinguish a uniform hypergraph with its M
outputs from a uniform string with advantage at most ε. -/
def PseudorandomOutputs (P : V k → F2) (u M s : ℕ) (ε : ℝ) : Prop :=
  Pseudorandom s ε fun ω : (Fin M → Hyperedge u k) × Key u => (ω.1, labs P ω.2 ω.1)

/-- Pseudorandomness for the sum of c copies of P (Definition 15.2): each of the m bits is the sum of the outputs at c
hyperedges, all under the same key. -/
def PseudorandomOutputSums (P : V k → F2) (u c m s : ℕ) (ε : ℝ) : Prop :=
  Pseudorandom s ε fun ω : (Fin m → Fin c → Hyperedge u k) × Key u =>
    (ω.1, (fun i => ∑ a, edgeOutput P ω.2 (ω.1 i a) : V m))

/-- The predicate is balanced: its sign has mean zero on uniform inputs. -/
def BalancedPredicate (P : V k → F2) : Prop := ((unif (V k)).ex fun w => sg (P w)) = 0

/-- List-unpredictability (Definition 15.9): a list of at most 2^τ keys, computed in size s from the view v, contains
the key κ with probability at most δ. -/
def Hid {Ω X K : Type} [Finite Ω] [Nonempty Ω] [Bits X] [Bits K] (v : Ω → X) (κ : Ω → K) (τ s : ℕ) (δ : ℝ) : Prop :=
  ∀ (L : Type) [Fintype L] (C : X → L → K), Fintype.card L ≤ 2 ^ τ → HasCirc C s →
    ((unif Ω).pr fun ω => ∃ l, C (v ω) l = κ ω) ≤ δ

/-! ## The bias of a key -/

/-- The bias of a key: the mean sign of its bits. -/
def bias {L : Type} [Finite L] [Nonempty L] (x : L → F2) : ℝ := (unif L).ex fun v => sg (x v)

/-- Lemma 15.8. (a) A uniform key rarely has a large bias. (b) At a uniform hyperedge, the output of a balanced
predicate has at most k times the bias of the key. (c) If the key has bias at most 1/2, a uniform hyperedge reads each
string of k bits with probability at least 4^-k. -/
def BiasBounds : Prop :=
  (∀ (u : ℕ) (t : ℝ), 0 < t → ((unif (Key u)).pr fun x => t < |bias x|) ≤ 1 / (2 ^ u * t ^ 2)) ∧
  (∀ (u k : ℕ) (P : V k → F2) (x : Key u), BalancedPredicate P →
    |(unif (Hyperedge u k)).ex fun a => sg (edgeOutput P x a)| ≤ k * |bias x|) ∧
  ∀ (u k : ℕ) (x : Key u) (w : V k), |bias x| ≤ 1 / 2 →
    1 / 4 ^ k ≤ (unif (Hyperedge u k)).pr fun a => (fun i => x (a i)) = w

/-! ## Sorting

By sorting its samples, an inverter gets hyperedges with some bits of its own choice. For Theorem 15.3 it chooses the
block of the key that each argument reads. For the labels it chooses the position that one argument reads. -/

/-- A sheet (Section 15.2). The key consists of blocks indexed by H, each with the positions L. A pattern chooses a
block for each of the k arguments, and a sheet holds one hyperedge for every pattern. -/
abbrev SheetOf (H L : Type) (k : ℕ) : Type := (Fin k → H) → Fin k → L

/-- The outputs of the sheet ξ. At the pattern t, argument i is read from the block t i of the key x. -/
def sheetOutputs {H L : Type} (P : V k → F2) (x : H → L → F2) (ξ : SheetOf H L k) : (Fin k → H) → F2 :=
  fun t => P fun i => x (t i) (ξ t i)

/-- A key of 2^j blocks of 2^u bits is list-unpredictable from G uniform sheets and their outputs. This is the
conclusion of Corollary 15.12. -/
def HiddenGivenSheets (P : V k → F2) (u j G τ s : ℕ) : Prop :=
  Hid (fun ω : (Fin G → SheetOf (V j) (V u) k) × (V j → Key u) => (ω.1, fun g => sheetOutputs P ω.2 (ω.1 g)))
    Prod.snd τ s (5 / 8)

/-- Corollary 15.12. The M samples of a one-way function can be sorted into G sheets, with B · 2^(j k) samples for each,
so the key stays hidden given the sheets. -/
def SortingByBlocks : Prop := ∃ c, ∀ (u j k G B M s τ : ℕ) (P : V k → F2), u + j ≤ τ → k ≤ τ → j * k ≤ τ → M ≤ 2 ^ τ →
  G * (2 ^ (j * k) * B) ≤ M → 8 * (2 ^ (j * k) * G) ≤ 2 ^ B →
  Inv P (u + j) M (s + 2 ^ (c * τ + c)) → HiddenGivenSheets P u j G τ s

/-- The key is list-unpredictable from G outputs for each position v. Each of them reads v in the last argument of the
predicate Q, and uniform positions in the others. This is the conclusion of Corollary 15.11. -/
def HiddenGivenSortedOutputs (Q : V k → F2 → F2) (u G τ s : ℕ) : Prop :=
  Hid (fun ω : (V u × Fin G → Hyperedge u k) × Key u =>
    (ω.1, fun r : V u × Fin G => Q (fun i => ω.2 (ω.1 r i)) (ω.2 r.1))) Prod.snd τ s (5 / 8)

/-- Corollary 15.11. A one-way predicate depends on some argument, and Q is the predicate with that argument singled
out. The key stays hidden when the samples are sorted by the position that this argument reads. -/
def SortingByOnePosition : Prop := ∃ c, ∀ (u k G B M s τ : ℕ) (P : V k → F2), u ≤ τ → k ≤ τ → M ≤ 2 ^ τ →
  G * (2 ^ u * B) ≤ M → 8 * (2 ^ u * G) ≤ 2 ^ B → Inv P u M (s + 2 ^ (c * τ + c)) →
  ∃ k' ≤ k, ∃ (Q : V k' → F2 → F2) (w : V k'), Q w 0 ≠ Q w 1 ∧ HiddenGivenSortedOutputs Q u G τ s

/-! ## Votes (Section 15.5) -/

section
variable {H L T : Type}

/-- The paper's a | a' for the guess g = (i, v, σ): the hyperedge that follows a before argument i, reads the position v
there, and follows a' afterwards. -/
def spliceGuess (g : Fin k × L × F2) (a' a : Fin k → L) : Fin k → L :=
  fun l => if l < g.1 then a l else if l = g.1 then g.2.1 else a' l

/-- The pattern that reads argument i from the block h, and all other arguments from the block b, for which we have a
predictor. -/
def votePattern (b : H) (i : Fin k) (h : H) : Fin k → H := fun l => if l = i then h else b

/-- One vote, for a predictor ψ of outputs in the block b and a guess g = (i, v, σ). The sample z is a sheet and a
reference hyperedge in the block b, with the outputs lz. The coins are a block h, fresh positions a', a coin of ψ and a
fair bit.

Let a be the sheet's hyperedge at `votePattern b i h`. The vote is on the key bit that argument i of a reads. If the
fair bit is 0, the vote is the output at a, plus the prediction at a | a', plus σ. Otherwise it is the opposite of the
same sum for the reference hyperedge, which on average cancels an unknown offset. -/
def vote (b : H) (ψ : (Fin k → L) → T → F2) (g : Fin k × L × F2) (z : SheetOf H L k × (Fin k → L))
    (lz : ((Fin k → H) → F2) × F2) (co : H × (Fin k → L) × T × F2) : F2 :=
  if co.2.2.2 = 0 then
    lz.1 (votePattern b g.1 co.1) + ψ (spliceGuess g co.2.1 (z.1 (votePattern b g.1 co.1))) co.2.2.1 + g.2.2
  else lz.2 + ψ (spliceGuess g co.2.1 z.2) co.2.2.1 + g.2.2 + 1

/-- The key that n votes elect. Its bit at position v of block h is the majority of the votes on that bit, and 0 in a
tie. -/
def majorityKey {n : ℕ} (b : H) (ψ : (Fin k → L) → T → F2) (g : Fin k × L × F2)
    (z : Fin n → SheetOf H L k × (Fin k → L)) (lz : Fin n → ((Fin k → H) → F2) × F2)
    (co : Fin n → H × (Fin k → L) × T × F2) (h : H) (v : L) : F2 :=
  if #{r | ((co r).1 = h ∧ (z r).1 (votePattern b g.1 (co r).1) g.1 = v) ∧ vote b ψ g (z r) (lz r) (co r) = 0} <
    #{r | ((co r).1 = h ∧ (z r).1 (votePattern b g.1 (co r).1) g.1 = v) ∧ vote b ψ g (z r) (lz r) (co r) = 1}
  then 1 else 0
end

/-- A form of Lemma 15.15. Suppose that ψ has correlation κ with the outputs in the block b, and that this block and its
outputs have small bias. Then for a fraction κ/(16k²) of the guesses, n votes elect the whole key, with all its blocks,
with probability 3/4.

Here a vote is one bit and concerns one random block. In the paper a sheet votes in every block, with a number that is
half the difference of two signs. -/
def VotesRecoverKey : Prop :=
  ∀ (H L T : Type) [Fintype H] [Nonempty H] [Fintype L] [Nonempty L] [Finite T] [Nonempty T] (k n u : ℕ) [NeZero k]
    (P : V k → F2) (x : H → L → F2) (b : H) (ψ : (Fin k → L) → T → F2) (κ : ℝ),
  0 < κ → Fintype.card H * Fintype.card L ≤ 2 ^ u → 2 ^ 11 * k ^ 2 * 2 ^ u * (u + 2 : ℝ) ≤ n * κ ^ 2 →
  |bias (x b)| ≤ 1 / 2 → |(unif (Fin k → L)).ex fun a => sg (P fun i => x b (a i))| ≤ κ / 2 →
  κ ≤ ((unif ((Fin k → L) × T)).ex fun w => sg (ψ w.1 w.2 + P fun i => x b (w.1 i))) →
  κ / (16 * k ^ 2) ≤ (unif (Fin k × L × F2)).pr fun g =>
    3 / 4 ≤ (unif ((Fin n → SheetOf H L k × (Fin k → L)) × (Fin n → H × (Fin k → L) × T × F2))).pr fun w =>
      majorityKey b ψ g w.1 (fun r => (sheetOutputs P x (w.1 r).1, P fun i => x b ((w.1 r).2 i))) w.2 = x

/-! ## The inverter (Section 15.6) -/

/-- The hyperedges that one attempt takes from its batch (Section 15.6): m tuples of c hyperedges for the predictor of a
sum, c lists of M hyperedges for the XOR lemma, and a sheet and a reference hyperedge for each of n votes. -/
abbrev BatchHyperedges (u j k c m M n : ℕ) : Type :=
  (Fin m → Fin c → Hyperedge u k) × (Fin c → Fin M → Hyperedge u k) × (Fin n → SheetOf (V j) (V u) k × Hyperedge u k)

/-- The outputs that go with the hyperedges of `BatchHyperedges`. -/
abbrev BatchOutputs (j k c m M n : ℕ) : Type :=
  (Fin m → Fin c → F2) × (Fin c → Fin M → F2) × (Fin n → ((Fin k → V j) → F2) × F2)

/-- The coins of one attempt, the paper's ω₁ to ω₄: those of the predictor of a sum, those of the XOR lemma, the guess,
and the coins of the n votes. -/
abbrev AttemptCoins (u j k c m n E R : ℕ) : Type :=
  HybridCoins (Fin c → Hyperedge u k) m × SummandCoins (Hyperedge u k) c E × (Fin k × V u × F2) ×
    (Fin n → V j × Hyperedge u k × Fin R × F2)

/-- The candidate for the key that one attempt computes from the batch o (Section 15.6). It turns the distinguisher A
into a predictor for sums in the block b (`hybridPredictor`), then into a predictor for single outputs
(`summandPredictor`), and takes the majority of the votes. La is the paper's Λ. -/
def candidateOfBatch {c m M n E R : ℕ} (La : ℕ) (A : (Fin m → Fin c → Hyperedge u k) × V m → F2) (b : V j)
    (co : AttemptCoins u j k c m n E R) (o : BatchHyperedges u j k c m M n × BatchOutputs j k c m M n) : V j → Key u :=
  majorityKey b
    (summandPredictor (R := R) La (hybridPredictor A o.1.1 (fun i => ∑ a, o.2.1 i a) co.1) o.1.2.1 o.2.2.1 co.2.1)
    co.2.2.1 o.1.2.2 o.2.2.2 co.2.2.2

/-- For fixed coins, the candidate has a circuit that is larger than the distinguisher by a polynomial factor ("Size" in
Section 15.6). -/
def CandidateHasSmallCircuit : Prop := ∃ C, ∀ (u j k c m M n E R La s τ : ℕ)
  (A : (Fin m → Fin c → Hyperedge u k) × V m → F2) (b : V j) (co : AttemptCoins u j k c m n E R),
  u + j ≤ τ → k ≤ τ → c ≤ τ → m ≤ 2 ^ τ → M ≤ 2 ^ τ → M ^ c ≤ 2 ^ τ → n ≤ 2 ^ τ → HasCirc A s →
  HasCirc (candidateOfBatch (M := M) La A b co) ((s + 1) * 2 ^ (C * τ + C))

/-- The reduction of Section 15.6, before its parameters are chosen. If P is balanced and a key of 2^j blocks stays
hidden given G sheets, then m sums of c outputs under a key of one block are pseudorandom with advantage δ.

The inverter divides the sheets into B batches, tries R' coin strings on each, and casts n votes in each attempt. In the
XOR lemma, ρ², 2^c ρ² and E are the paper's r, Λ and η₀. -/
def HiddenKeyGivesPseudorandomSums : Prop := ∃ C, ∀ (u j k c m n ρ E B R' G s τ : ℕ) (P : V k → F2) (δ : ℝ),
  BalancedPredicate P → 0 < c → 0 < m → 0 < E → 0 < δ → 0 < ρ →
  4 * m < δ * ρ ^ c → 128 * (2 ^ c * ρ ^ 2 : ℝ) * m ^ 2 ≤ δ ^ 2 * 4 ^ E →
  2 ^ 21 * k ^ 2 * 2 ^ (u + j) * (u + j + 2) * (2 ^ c * ρ ^ 2) ^ 2 ≤ n →
  32 ≤ δ * 2 ^ j → 2 ^ 14 * k ^ 2 * (2 ^ c * ρ ^ 2 : ℝ) ^ 2 ≤ δ * 2 ^ u →
  4096 * (2 ^ c * ρ ^ 2 : ℝ) ≤ B * δ →
  (2 ^ 31 * m ^ 4 * (2 ^ c * ρ ^ 2) ^ 3 * 2 ^ c * c * E * k ^ 2 * 2 ^ j : ℝ) ≤ R' * δ ^ 3 →
  B * (m * c + c * ρ ^ 2 + 2 * n) ≤ G →
  u + j ≤ τ → k ≤ τ → c ≤ τ → G ≤ 2 ^ τ → (ρ ^ 2) ^ c ≤ 2 ^ τ → R' ≤ 2 ^ τ →
  HiddenGivenSheets P u j G (2 * τ) ((s + 1) * 2 ^ (C * τ + C)) → PseudorandomOutputSums P u c m s δ

/-- Theorem 15.3. Let n = 2^u. If a balanced predicate is one-way at stretch 1 + 1/d for keys of 2^(e + 5) n bits, then
about n^(1 + 1/(4d)) sums of 60d outputs each are pseudorandom with advantage 1/e. The size of the attacker loses a
factor n^C. -/
def OneWayGivesPseudorandomSums : Prop := ∃ C, ∀ k d e, 0 < d → 0 < e →
  ∃ N, ∀ u ≥ N, ∀ (P : V k → F2) (i : ℕ), BalancedPredicate P →
  Inv P (u + (e + 5)) (2 ^ (u + (e + 5) + (u + (e + 5)) / d)) (2 ^ (i + C * u)) →
  PseudorandomOutputSums P u (60 * d) (2 ^ (u + u / (4 * d))) (2 ^ i) (1 / e)

/-! ## The hint problem (Section 16.1) -/

/-- A hard planted distribution exists (Definition 16.2). It draws a parameter c₀ and n hidden bits z, and a map f of
size T computes from them the selected labels, whose bits are indexed by J. Given the parameter and the planted matrix,
a circuit of size s finds all hidden bits with probability at most 3/4. -/
def Lock (n : ℕ) (J : Type) [Finite J] (T s : ℕ) : Prop :=
  ∃ (Ω D : Type) (_ : Finite Ω) (_ : Nonempty Ω) (_ : Bits D) (_ : Finite D)
    (c₀ : Ω → D) (z : Ω → V n) (f : D × V n → Fin n → J → F2),
    len D ≤ T ∧ HasCirc f T ∧ ∀ A : D × (Fin n → F2 → J → F2) → V n, HasCirc A s →
      ((unif (Ω × (Fin n → F2 → J → F2))).pr fun ω =>
        A (c₀ ω.1, plant₂ (f (c₀ ω.1, z ω.1)) (z ω.1) ω.2) = z ω.1) ≤ 3 / 4

/-- Lemma 16.3. If the key stays hidden given G outputs for each position, there is a hard planted distribution with 2^u
hidden bits. Each bit of a label uses g outputs, the paper's t₀. -/
def NeighborsGiveLabels : Prop := ∃ c, ∀ (J : Type) [Fintype J] (u k g B G s τ : ℕ) (Q : V k → F2 → F2) (w : V k),
  Q w 0 ≠ Q w 1 → 7 ≤ u → u ≤ τ → k ≤ τ →
  2 ^ u * G ≤ 2 ^ τ → 4 * Fintype.card J * g ≤ G → 4 ^ k * B ≤ g → 32 * (2 ^ u * Fintype.card J) ≤ 2 ^ B →
  HiddenGivenSortedOutputs Q u G 1 (2 * s + 2 ^ (c * τ + c)) → Lock (2 ^ u) J (2 ^ (c * τ + c)) s

/-- Some generalized hint problem with labels of m bits is hard at level E: no circuit of size 2^E guesses the hidden
bit i₀ with advantage 2^-E for every parameter and all hidden bits. T bounds the length of the parameter, the number of
hidden bits and the size of the map f. -/
def Hard (m T E : ℕ) : Prop := ∃ (r v : ℕ) (f : V r × V v → Fin v → V m) (i₀ : Fin v),
  r ≤ T ∧ v ≤ T ∧ HasCirc f T ∧ ¬Solved f i₀ (2 ^ E) (1 / 2 ^ E)

/-- A form of Lemma 16.4. A hard planted distribution with labels of 2m bits gives a generalized hint problem with
labels of m bits that is hard at level E. -/
def LabelsGiveHardBit : Prop := ∃ c, ∀ n m T τ E K : ℕ,
  n ≤ 2 ^ τ → m ≤ 2 ^ τ → E ≤ 2 ^ τ → T ≤ 2 ^ τ → 7 * E + c * τ + c ≤ K →
  Lock n (Fin m ⊕ Fin m) T (2 ^ K) → Hard m (2 ^ (c * τ + c)) E

/-- Lemma 15.6. Pseudorandomness with advantage 1/4 gives a generator with public index that doubles its length and has
advantage 2^-E. Its seed consists of ν keys. -/
def OutputsGiveStrongGenerator : Prop := ∀ (u k ν τ E K K' : ℕ) (P : V k → F2),
  u ≤ τ → k + 1 ≤ τ → 2 * (ν * 2 ^ u) ≤ 2 ^ τ → E + τ + 3 ≤ ν → K' + 6 * E + 14 * τ + 30 ≤ K →
  PseudorandomOutputs P u (2 * (ν * 2 ^ u)) (2 ^ K) (1 / 4) →
  LongLabels.Gen (ν * 2 ^ u) (2 * (ν * 2 ^ u)) (2 ^ (5 * τ + 5)) (2 ^ K') (1 / 2 ^ E)

/-- Pseudorandomness remains true for fewer outputs, a smaller size and a larger advantage (Lemma 15.4(b)). -/
def PseudorandomOutputsMonotone : Prop := ∀ (u k M M' s s' : ℕ) (ε ε' : ℝ) (P : V k → F2), M' ≤ M → s' ≤ s → ε ≤ ε' →
  PseudorandomOutputs P u M s ε → PseudorandomOutputs P u M' s' ε'

/-- A form of Theorem 16.1. If P is one-way and P' is pseudorandom for all keys of at least 2^z bits, then circuits of
size 2^κ do not solve the hint problem with 2^y hidden bits. -/
def HintHardAtFixedSizes : Prop := ∀ k k' d d', 0 < d → 0 < d' → ∃ F z₀, 0 < F ∧
  ∀ (P : V k → F2) (P' : V k' → F2) (z y κ : ℕ), z₀ ≤ z → F * z ≤ y → 32 * (κ + y) ≤ 2 ^ z →
  (∀ u, z ≤ u → Inv P u (2 ^ (u + u / d)) (2 ^ (32 * (κ + y))) ∧
    PseudorandomOutputs P' u (2 ^ (u + u / d')) (2 ^ (32 * (κ + y))) (1 / 4)) →
  ¬ThreeXors.HintSolved (2 ^ y) ((2 ^ y) ^ 3) (2 ^ κ)

/-! ## Passing between the forms of one-wayness and pseudorandomness -/

/-- One-wayness at stretch 1 + 1/d (Definition 15.1): for all large u, against each size 2^j that `L u j` allows. -/
def OneWayAtStretch (P : V k → F2) (d : ℕ) (L : ℕ → ℕ → Prop) : Prop :=
  ∃ N, ∀ u ≥ N, ∀ j, L u j → Inv P u (2 ^ (u + u / d)) (2 ^ j)

/-- Pseudorandomness at stretch 1 + 1/d with advantage 1/e (Definition 15.1): for all large u, against each size 2^j
that `L u j` allows. -/
def PseudorandomAtStretch (P : V k → F2) (d e : ℕ) (L : ℕ → ℕ → Prop) : Prop :=
  ∃ N, ∀ u ≥ N, ∀ j, L u j → PseudorandomOutputs P u (2 ^ (u + u / d)) (2 ^ j) (1 / e)

/-- One-wayness with the hypergraph and the key written as strings of bits implies one-wayness as this file defines
it. -/
def OneWayOnTuples : Prop := ∀ (k d : ℕ) (P : V k → F2) (L : ℕ → ℕ → Prop),
  ThreeXors.GoldreichOneWay P d L → OneWayAtStretch P d L

/-- Pseudorandomness with the hypergraph and the key written as strings of bits implies pseudorandomness as this file
defines it. -/
def PseudorandomOnTuples : Prop := ∀ (k d e : ℕ) (P : V k → F2) (L : ℕ → ℕ → Prop),
  GoldreichPseudorandom P d e L → PseudorandomAtStretch P d e L

/-- Pseudorandomness as this file defines it implies pseudorandomness for strings of bits. -/
def PseudorandomOnStrings : Prop := ∀ (k d e : ℕ) (P : V k → F2) (L : ℕ → ℕ → Prop),
  PseudorandomAtStretch P d e L → GoldreichPseudorandom P d e L

/-- If Goldreich's function is pseudorandom, it is a local generator with the hypergraph as its public index (a form of
Lemma 15.4(d)). -/
def GoldreichIsLocalGenerator : Prop := ∀ (k d e : ℕ) (P : V k → F2) (L : ℕ → ℕ → Prop),
  GoldreichPseudorandom P d e L → Local.LocalGenerator k d 6 e L

/-- A predicate that is 1 on half of its inputs has mean sign zero. -/
def MeanSignZeroOfBalanced : Prop := ∀ (k : ℕ) (P : V k → F2), ThreeXors.IsBalanced P → BalancedPredicate P

/-- The sum of c copies of P is itself a predicate, on c k bits (Definition 15.2), so pseudorandom sums are pseudorandom
outputs of one predicate. -/
def SumsAreOutputs : Prop := ∀ (k c : ℕ) (P : V k → F2), ∃ P' : V (c * k) → F2,
  ∀ (u m s : ℕ) (ε : ℝ), PseudorandomOutputSums P u c m s ε → PseudorandomOutputs P' u m s ε

/-- Lemma 15.4(c). If there are at least two more outputs than key bits, pseudorandomness with advantage 1/4 implies
one-wayness. -/
def OneWayOfPseudorandom : Prop := ∃ c, ∀ (u k M s τ : ℕ) (P : V k → F2), u ≤ τ → k ≤ τ → M ≤ 2 ^ τ → 2 ^ u + 2 ≤ M →
  PseudorandomOutputs P u M (s + 2 ^ (c * τ + c)) (1 / 4) → Inv P u M s

end AnyPredicate
