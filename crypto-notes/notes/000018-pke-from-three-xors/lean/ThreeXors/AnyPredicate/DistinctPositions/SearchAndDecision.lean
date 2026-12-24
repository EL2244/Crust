import ThreeXors.AnyPredicate.ToParities.SearchAndDecisionProblems
import Foundations.Prob.ClosePi

/-! # Distinct positions: the definitions and two steps

In this folder the positions within a sample are distinct. The aim is to reach noisy parities with independent
positions, to which `AnyPredicate/ToParities` applies. The samples are too many to ignore the difference, since among
independent positions some tuples will have a repetition.

This file defines hardness of finding the key (`KeyHardToFindDistinct`), pseudorandomness (`PseudorandomDistinct`) and
list decoders (`ListsDistinct`) for distinct positions. It also states that a list gives the key, and that
pseudorandomness hides the key.

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace DistinctPositions
open Pke KeySearch Finset Classical NoisyPredicate
open AnyPredicate (Hyperedge)

/-- A tuple of k distinct positions in a key of 2^u bits. -/
abbrev DistinctTuple (u k : ℕ) : Type := {a : Hyperedge u k // Function.Injective a}

section
variable {u k M : ℕ} {T : Type}

/-- What an attacker sees of samples with distinct positions: the positions and the outputs. -/
def distinctView (P : V k → T → F2) (x : Key u) (ω : Fin M → DistinctTuple u k × T) : View u k M :=
  view P x fun i => ((ω i).1.1, (ω i).2)

variable [Finite T] [Nonempty T]

/-- Given M samples of P with distinct positions, no circuit of size s finds a uniform key with probability above p. -/
def KeyHardToFindDistinct (P : V k → T → F2) (u M s : ℕ) [Nonempty (DistinctTuple u k)] (p : ℝ) : Prop :=
  ∀ A : View u k M → Key u, HasCirc A s →
    ((unif ((Fin M → DistinctTuple u k × T) × Key u)).pr fun ω => Found P (A (distinctView P ω.2 ω.1)) ω.2) ≤ p

/-- No circuit of size s tells the outputs of M samples of P with distinct positions from uniform bits with advantage
above ε. The advantage is bounded in one direction only. -/
def PseudorandomDistinct (P : V k → T → F2) (u M s : ℕ) [Nonempty (DistinctTuple u k)] (ε : ℝ) : Prop :=
  ∀ D : View u k M → F2, HasCirc D s →
    ((unif ((Fin M → DistinctTuple u k × T) × Key u)).pr fun ω => D (distinctView P ω.2 ω.1) = 1) -
      ((unif ((Fin M → DistinctTuple u k) × V M)).pr fun ω => D (fun i => (ω.1 i).1, ω.2) = 1) ≤ ε

/-- There is a list decoder for M samples with distinct positions. Except with probability δ over the key, the samples
and the coins, each bit value fills a fraction at least 2^-j of the key, and a randomized circuit of size s outputs a
list that contains it. -/
def ListsDistinct (P : V k → T → F2) (u M : ℕ) [Nonempty (DistinctTuple u k)] (L : Type) [Fintype L] (s j : ℕ) (δ : ℝ) :
    Prop :=
  ∃ (C : Type) (_ : Finite C) (_ : Nonempty C) (F : C → View u k M → L → Key u), (∀ c, HasCirc (F c) s) ∧
    1 - δ ≤ (unif (Key u × C × (Fin M → DistinctTuple u k × T))).pr fun w =>
      (∀ b, 1 / 2 ^ j ≤ (unif (V u)).pr fun v => w.1 v = b) ∧ ∃ l, F w.2.1 (distinctView P w.1 w.2.2) l = w.1

end

/-- With distinct positions too, n further samples select the key from a list, and each candidate adds 2^-B to the
error. So any bound p on the probability of finding the key is close to 1. -/
def KeyIsSelectedDistinct : Prop :=
  ∃ c, ∀ (u k j B n M M' s τ : ℕ) [Nonempty (DistinctTuple u k)] (T L : Type) [Finite T] [Nonempty T] [Fintype L]
    (P : V k → T → F2) (δ p : ℝ),
    Reads P → (j + 3) * k + 1 ≤ u → u ≤ τ → k ≤ τ → M ≤ 2 ^ τ → Fintype.card L ≤ 2 ^ τ →
    M' + n ≤ M → 16 * Nat.card T ^ 4 * 2 ^ (u + (j + 1) * k) * B ≤ n →
    ListsDistinct P u M' L s j δ → KeyHardToFindDistinct P u M (s + 2 ^ (c * τ + c)) p → 1 - (δ + 2 ^ τ / 2 ^ B) ≤ p

/-- With distinct positions too, if enough samples are pseudorandom with advantage 3/4, then the key cannot be found
with probability above 7/8. -/
def PseudorandomnessHidesKeyDistinct : Prop :=
  ∃ c, ∀ (u k M s τ : ℕ) [Nonempty (DistinctTuple u k)] (T : Type) [Finite T] [Nonempty T] (P : V k → T → F2),
    Reads P → 4 * k + 7 ≤ u → u ≤ τ → M ≤ 2 ^ τ → 2 ^ (4 * k + 14) * Nat.card T ^ 4 * 2 ^ u ≤ M →
    PseudorandomDistinct P u M (s + 2 ^ (c * τ + c)) (3 / 4) → KeyHardToFindDistinct P u M s (7 / 8)

end DistinctPositions
