import PermutedCodes.HeavyNoise.Flats
import PermutedCodes.Interpolation.Columns
import PermutedCodes.Interpolation.Computing

/-!
# The tests for heavy noise (Section 9.1)

The test `B` interpolates along the flats that come from every column but the last, every relabeling and every guess of
the error positions. It guesses no errors in the last column, and accepts if some relabeling of that column is a common
zero. Since the last column is only rarely free of errors, the test `B'` repeats `B` on polynomially many blocks of rows.
-/

noncomputable section

namespace PermutedCodes.HeavyNoise

open Complexity Finset Equiv

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {N Q T : ℕ}

/-- The monomials that must be absent for some guess `E` of the error positions. -/
def guessedExponents (k T : ℕ) : Finset (Fin T → ℕ) :=
  ({E | #E = maxErrors k T} : Finset (Finset (Fin T))).biUnion fun E => flatExponents (rho k * T) T E

/-- All the relabelings of all the columns but `last`. -/
def relabeledColumns (Y : Fin T → Fin N → K) (last : Fin N) : Finset (Fin T → K) :=
  (univ.erase last).biUnion fun i => univ.image fun (π : Perm K) t => π (Y t i)

/-- The common zeros of the polynomials of degree `ρ T` that vanish to order `T` along all the guessed flats. -/
def predicted (k : ℕ) (Y : Fin T → Fin N → K) (last : Fin N) : Set (Fin T → K) :=
  commonZeros (rho k * T / Fintype.card K + 1)
    (polys K T (rho k * T) ⊓ solutions (guessedExponents k T ×ˢ relabeledColumns Y last))

/-- Some relabeling of the last column is predicted by the other columns. -/
def Accepts (k : ℕ) (Y : Fin T → Fin N → K) : Prop :=
  ∃ last : Fin N, last.1 + 1 = N ∧ ∃ π : Perm K, (fun t => π (Y t last)) ∈ predicted k Y last

/-- The `b`-th block of `T` rows. -/
def block (T b : ℕ) (Y : Fin Q → Fin N → K) : Fin T → Fin N → K :=
  fun t i => if h : t.1 + T * b < Q then Y ⟨t.1 + T * b, h⟩ i else 0

open Classical in
/-- **Algorithm `B`** reads `T = ⌈2 log₂ N⌉` rows. -/
def flatTest (k : ℕ) : Test K := fun Y => decide (Accepts k (block (height 2 Y.2.1) 0 Y.2.2))

/-- The number `T k ^ T` of blocks that `B'` reads. -/
def numBlocks (k N : ℕ) : ℕ := height 2 N * k ^ height 2 N

open Classical in
/-- **Algorithm `B'`** accepts if `B` accepts some block. -/
def repeatedTest (k : ℕ) : Test K := fun Y =>
  decide (∃ b : Fin (numBlocks k Y.2.1), Accepts k (block (height 2 Y.2.1) b Y.2.2))

/-! ## Running time -/

variable [Coded K] {α : Type} {e : α → Tree}

theorem pdec_accepts (k : ℕ) {T N : α → ℕ} {Y : ∀ x, Fin (T x) → Fin (N x) → K} (hT : PTime e T)
    (short : PBound e fun x => 2 ^ T x) (hN : PTime e N) (hY : PTime e Y) : PDec e fun x => Accepts k (Y x) := by
  have few := pbound_monomials (τ := fun x => rho k * T x) short (rho k) fun _ => le_rfl
  have sets : Listed e fun x => Finset (Fin (T x)) := .finset (.fin hT) (by simpa using short)
  have guesses : PTime e fun x => guessedExponents k (T x) := by
    have := ptime_exponents hT (by polytime) few
    polytime
  unfold Accepts predicted
  polytime [pdec_commonZeros_solutions]

theorem ptime_numBlocks (k : ℕ) {N : α → ℕ} (hN : PTime e N) : PTime e fun x => numBlocks k (N x) := by
  have : PBound e fun x => k ^ height 2 (N x) := ((pbound_two_pow_height hN.pbound 2).pow k).of_le fun x =>
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans_eq (pow_right_comm ..)
  polytime

theorem polyTime_flatTest (k : ℕ) : PolyTime (flatTest (K := K) k) := by
  have := pbound_two_pow_height (e := enc) (N := fun Y : Input K => Y.2.1) (by polytime) 2
  polytime [pdec_accepts]

theorem polyTime_repeatedTest (k : ℕ) : PolyTime (repeatedTest (K := K) k) := by
  have := pbound_two_pow_height (e := enc) (N := fun Y : Input K => Y.2.1) (by polytime) 2
  polytime [pdec_accepts, ptime_numBlocks]

end PermutedCodes.HeavyNoise
