import ThreeXors.Background.Library
import Foundations.Circuit.OnBits
import Foundations.Prob.Pairwise

/-! # Keys and samples

The first objects of Definition 15.1. A position is a string of u bits, a key has one bit at each position, and a
hyperedge is a tuple of k positions. The output at a hyperedge is the predicate of the key bits that it names, and a
sample is a hyperedge together with its output. -/

noncomputable section
namespace KeySearch
open Pke

/-- A key of n = 2^u bits, as a map from positions, which are strings of u bits, to bits. -/
abbrev Key (u : ℕ) : Type := V u → F2

/-- A hyperedge with one position set apart from k others, for a predicate in which the key bit at that position enters
by an XOR. The main theorem does not need it. -/
abbrev XorHyperedge (u k : ℕ) : Type := (Fin k → V u) × V u

/-- The output of Goldreich's function at the hyperedge a, for the predicate q and the key x. -/
def edgeOutput {u k : ℕ} (q : V k → F2) (x : Key u) (a : Fin k → V u) : F2 := q fun j => x (a j)

end KeySearch
