import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import ThreeXors.ThreeObjects.InvertingToDistinguishing.RandomLocalFunctions

/-! # From any predicate to noisy parities: the definitions and the steps

A randomized predicate P reads k bits of a key of 2^u bits, and a hidden coin. This folder shows that if its samples
hide the key, then some noisy parities are pseudorandom. A distinguisher for sums of noisy parities gives a list
decoder, that is, a circuit that computes a short list containing the key. Samples of P can be turned into noisy
parities, and further samples select the key from the list.

This file defines the problems and states the steps. In each step τ bounds u and k, and 2^τ bounds the numbers of
samples and candidates, so a size 2^O(τ) is polynomial.

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyPredicate
open Pke KeySearch Finset Classical
open AnyPredicate (Hyperedge)

/-- What an attacker sees of M samples: the k positions of each, as strings of u bits, and the M outputs. -/
abbrev View (u k M : ℕ) : Type := (Fin M → Hyperedge u k) × V M

section
variable {u k r M : ℕ} {T T' N : Type}

/-- What an attacker sees of the samples ω of P under the key x. A sample consists of its positions and a coin, and the
coin stays hidden. -/
def view (P : V k → T → F2) (x : Key u) (ω : Fin M → Hyperedge u k × T) : View u k M :=
  (fun i => (ω i).1, fun i => P (fun l => x ((ω i).1 l)) (ω i).2)

/-- The noisy parity of k bits, as a randomized predicate. The function ν turns the coin into the noise bit. -/
def par (k : ℕ) (ν : N → F2) : V k → N → F2 := fun z n => ∑ i, z i + ν n

/-- A noise bit of rate a/(b + 1), as a function of a uniform coin. -/
def nz (a b : ℕ) : Fin (b + 1) → F2 := fun t => if t.1 < a then 1 else 0

/-- The key x has as many zeros as ones on the set H of positions. -/
def BalancedOn (H : V u → Prop) (x : Key u) : Prop :=
  ((unif (V u)).pr fun v => H v ∧ x v = 0) = (unif (V u)).pr fun v => H v ∧ x v = 1

variable [Finite T] [Nonempty T] [Finite T'] [Nonempty T'] [Finite N] [Nonempty N]

/-- The probability that P outputs 1 on the input z. -/
def mean (P : V k → T → F2) (z : V k) : ℝ := (unif T).pr fun t => P z t = 1

/-- The output distribution of P depends on its input. This is `Varies` with real probabilities. -/
def Reads (P : V k → T → F2) : Prop := ∃ z z', mean P z ≠ mean P z'

/-- The candidate x' counts as the key x. The complement of x counts too if complementing all inputs preserves the mean
of P, since then no sample tells the two apart. -/
def Found (P : V k → T → F2) (x' x : Key u) : Prop :=
  x' = x ∨ ((∀ z, mean P (fun i => z i + 1) = mean P z) ∧ x' = fun v => x v + 1)

/-- Given M samples of P, no circuit of size s finds a uniform key with probability above p. -/
def KeyHardToFind (P : V k → T → F2) (u M s : ℕ) (p : ℝ) : Prop := ∀ A : View u k M → Key u, HasCirc A s →
  ((unif ((Fin M → Hyperedge u k × T) × Key u)).pr fun ω => Found P (A (view P ω.2 ω.1)) ω.2) ≤ p

/-- Under a uniform key, M samples of P are pseudorandom, for size s and advantage ε. -/
def SamplesPseudorandom (P : V k → T → F2) (u M s : ℕ) (ε : ℝ) : Prop :=
  Pseudorandom s ε fun ω : (Fin M → Hyperedge u k × T) × Key u => view P ω.2 ω.1

/-- Under a uniform key, m sums of c noisy parities are pseudorandom. Each parity has k positions, and all positions are
public. -/
def SumsPseudorandom (k : ℕ) (ν : N → F2) (u c m s : ℕ) (ε : ℝ) : Prop :=
  Pseudorandom s ε fun ω : (Fin m → Fin c → Hyperedge u k × N) × Key u =>
    ((fun i a => (ω.1 i a).1, fun i => ∑ a, par k ν (fun l => ω.2 ((ω.1 i a).1 l)) (ω.1 i a).2) :
      (Fin m → Fin c → Hyperedge u k) × V m)

/-- There is a list decoder for M samples of P: a randomized circuit of size s that outputs candidates indexed by L. For
every good key, the key is among them except with probability δ. -/
def Lists (P : V k → T → F2) (u M : ℕ) (L : Type) [Fintype L] (s : ℕ) (Good : Key u → Prop) (δ : ℝ) : Prop :=
  ∃ (C : Type) (_ : Finite C) (_ : Nonempty C) (F : C → View u k M → L → Key u), (∀ c, HasCirc (F c) s) ∧
    ∀ x, Good x → 1 - δ ≤ (unif (C × (Fin M → Hyperedge u k × T))).pr fun w => ∃ l, F w.1 (view P x w.2) l = x

/-- P projects to a noisy parity of its inputs e. That is, if the other inputs are uniform and the output is passed
through g with a fresh coin, then the result is distributed as the parity of the inputs e plus the noise ν. -/
def Proj (P : V k → T → F2) (e : Fin (r + 1) ↪ Fin k) (g : F2 → T' → F2) (ν : N → F2) : Prop := ∀ z : V k,
  ((unif (V k × T × T')).pr fun w => g (P (fun i => if ∃ j, e j = i then z i else w.1 i) w.2.1) w.2.2 = 1) =
    mean (par (r + 1) ν) fun j => z (e j)

end

/-- **Every predicate contains a parity.** A randomized predicate with non-constant mean projects to a parity of at
least one input, with noise of rate below 1/2. -/
def PredicateContainsParity : Prop :=
  ∀ (k : ℕ) (T : Type) [Finite T] [Nonempty T] (P : V k → T → F2), Reads P →
    ∃ (r : ℕ) (e : Fin (r + 1) ↪ Fin k) (T' N : Type) (_ : Finite T') (_ : Nonempty T') (_ : Finite N) (_ : Nonempty N)
      (g : F2 → T' → F2) (ν : N → F2),
      Proj P e g ν ∧ ((unif N).pr fun n => ν n = 1) < 1 / 2

/-- There are at most 2^(3u + 1) sets of positions, each of density at least 2^-j, such that all keys but a fraction
2 · 2^(-2^j) are balanced on one of them. -/
def BalancedSetsExist : Prop :=
  ∀ u j : ℕ, j ≤ u → ∃ (J : Type) (_ : Fintype J) (H : J → V u → Prop),
    Fintype.card J ≤ 2 ^ (3 * u + 1) ∧ (∀ i, 1 / 2 ^ j ≤ (unif (V u)).pr (H i)) ∧
    ((unif (Key u)).pr fun x => ¬∃ i, BalancedOn (H i) x) ≤ 2 / 2 ^ 2 ^ j

/-- A list decoder for M' noisy parities gives one for a predicate that projects to them. It works for the keys that are
balanced on a given set H of density at least 2^-j. Each parity costs 2^(j k) B samples and adds 2^-B to the error. -/
def ListsTransferToPredicate : Prop :=
  ∃ c, ∀ (u k r j B M M' s τ : ℕ) (T T' N L : Type)
    [Finite T] [Nonempty T] [Finite T'] [Nonempty T'] [Finite N] [Nonempty N] [Fintype L]
    (P : V k → T → F2) (e : Fin (r + 1) ↪ Fin k) (g : F2 → T' → F2) (ν : N → F2) (H : V u → Prop) (δ : ℝ),
    Proj P e g ν → 1 / 2 ^ j ≤ (unif (V u)).pr H →
    u ≤ τ → k ≤ τ → M ≤ 2 ^ τ → M' * (2 ^ (j * k) * B) ≤ M → 0 < B →
    Lists (par (r + 1) ν) u M' L s (fun _ => True) δ →
    Lists P u M L (s + 2 ^ (c * τ + c)) (BalancedOn H) (δ + M' / 2 ^ B)

/-- **A distinguisher gives a list decoder.** If m sums of c noisy parities can be distinguished with advantage above δ,
then a list decoder for the noisy parities fails with probability at most 2^-z, for every key.

It reads B batches of samples and computes R' candidates from each. A batch has m c samples for predicting sums, c ρ²
for passing from sums to single outputs, and n for the votes on the key bits. -/
def DistinguisherGivesList : Prop :=
  ∃ C, ∀ (u r c m n ρ E B R' M z s τ : ℕ) (N : Type) [Finite N] [Nonempty N] (ν : N → F2) (δ : ℝ),
    0 < c → 0 < m → 0 < E → 0 < δ → 0 < ρ → 0 < z →
    4 * m < δ * ρ ^ c → 128 * (2 ^ c * ρ ^ 2 : ℝ) * m ^ 2 ≤ δ ^ 2 * 4 ^ E →
    2 ^ 23 * 2 ^ u * (u + 2) * (2 ^ c * ρ ^ 2) ^ 4 ≤ n →
    1024 * (2 ^ c * ρ ^ 2 : ℝ) * z ≤ B * δ ^ 2 →
    (2 ^ 31 * m ^ 4 * (2 ^ c * ρ ^ 2) ^ 4 * 2 ^ c * c * E : ℝ) ≤ R' * δ ^ 3 →
    B * (m * c + c * ρ ^ 2 + n) ≤ M →
    u ≤ τ → r + 1 ≤ τ → c ≤ τ → M ≤ 2 ^ τ → (ρ ^ 2) ^ c ≤ 2 ^ τ → R' ≤ 2 ^ τ →
    ¬SumsPseudorandom (r + 1) ν u c m s δ →
    Lists (par (r + 1) ν) u M (Fin B × Fin R') ((s + 1) * 2 ^ (C * τ + C)) (fun _ => True) (1 / 2 ^ z)

/-- If sums of c noisy parities of k positions are pseudorandom, then so are noisy parities of c k positions, at some
rational noise rate below 1/2. -/
def SumsAreParities : Prop :=
  ∀ (k c : ℕ) (N : Type) [Finite N] [Nonempty N] (ν : N → F2), ((unif N).pr fun n => ν n = 1) < 1 / 2 →
    ∃ a b : ℕ, 2 * a ≤ b ∧ ∀ (u m s : ℕ) (ε : ℝ),
      SumsPseudorandom k ν u c m s ε → SamplesPseudorandom (par (c * k) (nz a b)) u m s ε

/-- **Further samples select the key from a list.** So any bound p on the probability of finding the key is close to 1.
Each bit value has to fill a fraction at least 2^-j of each good key. The selection takes n samples, and each candidate
adds 2^-B to the error. -/
def KeyIsSelectedFromList : Prop :=
  ∃ c, ∀ (u k j B n M M' s τ : ℕ) (T L : Type) [Finite T] [Nonempty T] [Fintype L]
    (P : V k → T → F2) (Good : Key u → Prop) (δ δ' p : ℝ),
    Reads P → (∀ x, Good x → ∀ b, 1 / 2 ^ j ≤ (unif (V u)).pr fun v => x v = b) →
    ((unif (Key u)).pr fun x => ¬Good x) ≤ δ' → 0 ≤ δ →
    u ≤ τ → k ≤ τ → M ≤ 2 ^ τ → Fintype.card L ≤ 2 ^ τ →
    M' + n ≤ M → 16 * Nat.card T ^ 4 * 2 ^ (u + (j + 1) * k) * B ≤ n →
    Lists P u M' L s Good δ →
    KeyHardToFind P u M (s + 2 ^ (c * τ + c)) p → 1 - (δ + δ' + 2 ^ τ / 2 ^ B) ≤ p

/-- Let the number of samples be a large enough multiple of the key length. If they are pseudorandom with advantage 3/4,
then the key cannot be found with probability above 7/8. -/
def PseudorandomnessHidesKey : Prop :=
  ∃ c, ∀ (u k M s τ : ℕ) (T : Type) [Finite T] [Nonempty T] (P : V k → T → F2), Reads P →
    7 ≤ u → u ≤ τ → k ≤ τ → M ≤ 2 ^ τ → 2 ^ (4 * k + 12) * Nat.card T ^ 4 * 2 ^ u ≤ M →
    SamplesPseudorandom P u M (s + 2 ^ (c * τ + c)) (3 / 4) → KeyHardToFind P u M s (7 / 8)

/-- List decoders for several sets of keys give a list decoder for their union, with the same error. -/
def ListsCanBeJoined : Prop :=
  ∀ (u k M s : ℕ) (T L J : Type) [Finite T] [Nonempty T] [Fintype L] [Fintype J]
    (P : V k → T → F2) (Good : J → Key u → Prop) (δ : ℝ),
    (∀ i, Lists P u M L s (Good i) δ) → Lists P u M (J × L) (Fintype.card J * s) (fun x => ∃ i, Good i x) δ

/-- **The reduction at one key length.** Suppose that circuits that see 2^(u + ⌊u/d⌋) samples of P miss the key with
probability at least 1/(`rare` k d u). Then 2^(u + ⌊u/(4d)⌋) sums, each of 60 d of the noisy parities to which P
projects, are pseudorandom. The size loses a factor 2^(C u). -/
def HiddenKeyGivesSums : Prop :=
  ∃ C, ∀ (k r d : ℕ) (T T' N : Type) [Finite T] [Nonempty T] [Finite T'] [Nonempty T'] [Finite N] [Nonempty N]
    (P : V k → T → F2) (e : Fin (r + 1) ↪ Fin k) (g : F2 → T' → F2) (ν : N → F2),
    0 < d → Reads P → Proj P e g ν → ∃ u₀, ∀ u ≥ u₀, ∀ i,
      KeyHardToFind P u (2 ^ (u + u / d)) (2 ^ (i + C * u)) (1 - 1 / 2 ^ 2 ^ (u / (20 * d * (k + 1)))) →
      SumsPseudorandom (r + 1) ν u (60 * d) (2 ^ (u + u / (4 * d))) (2 ^ i) (1 / 4)

end NoisyPredicate
