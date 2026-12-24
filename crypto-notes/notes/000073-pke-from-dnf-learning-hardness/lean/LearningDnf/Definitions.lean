import Mathlib
import Shared.Complexity.Definitions.DecisionTree
import BlockCiphers.Standard.Encryption
import BlockCiphers.Standard.Learning

/-! # Definitions: what is hard to learn, and what it means for encryption to exist

Finite distributions (`Law`), circuits, DNF formulas, decision trees and encryption schemes are those of the shared library.
Learning from random examples (`CanLearn`) and the statement `PKE β` are common to several of our papers, and are in the last
two imports. -/

noncomputable section
namespace LearningDnf
open Filter Complexity Cryptography BlockCiphers.Standard

/-! ## Classes of functions of N variables -/

/-- A point gives each variable a value. -/
abbrev Point (N : ℕ) : Type := Fin N → Bool

/-- The DNF formulas with at most N terms. -/
def dnfs (N : ℕ) : Set (Point N → Bool) := {f | ∃ F : DNF (Fin N), F.length ≤ N ∧ F.eval = f}

/-- The DNF formulas with at most N terms, each with at most 4 log N literals. -/
def narrowDnfs (N : ℕ) : Set (Point N → Bool) :=
  {f | ∃ F : DNF (Fin N), F.length ≤ N ∧ F.WidthAtMost (4 * Nat.log 2 N) ∧ F.eval = f}

/-- The decision trees with at most N leaves. -/
def decisionTrees (N : ℕ) : Set (Point N → Bool) := {f | ∃ T : DecisionTree (Fin N) Bool, T.size ≤ N ∧ T.eval = f}

/-- The K-juntas: the functions that depend on at most K of the variables. -/
def juntas (K N : ℕ) : Set (Point N → Bool) := {f | ∃ S : Finset (Fin N), S.card ≤ K ∧ DependsOn f S}

/-! ## Learning from random examples -/

/-- The set that contains only the uniform distribution of the points. -/
def uniformOnly (N : ℕ) : Set (Law (Point N)) := {unif (Point N)}

/-- The set of all distributions of the points. -/
def allDistributions (N : ℕ) : Set (Law (Point N)) := Set.univ

/-- **Definition 7.1.** The class C is learnable in size s under the distributions in 𝒟. One probabilistic circuit with at most
s gates predicts the label of a new point from s examples, with error at most 1/N for every function in C and every
distribution in 𝒟. -/
def Learnable {N : ℕ} (C : Set (Point N → Bool)) (𝒟 : Set (Law (Point N))) (s : ℕ) : Prop :=
  CanLearn (fun f D => f ∈ C ∧ D ∈ 𝒟) s (1 / N)

/-- For all large powers of two N = 2^m, the class C N is not learnable in size N^(exponent m), rounded down. -/
def HardToLearn (C : ∀ N, Set (Point N → Bool)) (𝒟 : ∀ N, Set (Law (Point N))) (exponent : ℕ → ℝ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ¬Learnable (C (2 ^ m)) (𝒟 (2 ^ m)) ⌊((2 : ℝ) ^ m) ^ exponent m⌋₊

/-! ## Encryption -/

/-- **Definition 7.2, for chosen plaintexts.** One polynomial-time scheme has the following properties for every j and all
large t. All keys but a fraction 1/t^j always decrypt correctly, and circuits of size t^j have advantage at most 1/t^j in a
chosen-plaintext attack. This implies the library's `EncryptionExists Polynomially`, which asks less of correctness. -/
def PassiveEncryptionExists : Prop :=
  ∃ (p s c : ℕ → ℕ) (E : ∀ t, Encryption (Str (p t)) (Str (s t)) F2 (Str (c t))),
    Encryption.IsEfficient E ∧ Polynomially fun t S ε => (E t).CorrectForMostKeys ε ∧ (E t).CPA S ε

end LearningDnf
