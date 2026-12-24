import ThreeXors.Compression.NoiseSpaces.TracksColorsAndGrids

/-! # The constants that describe windows

The terms that describe windows grow with each pass of the reduction for invariance under shifts. This file defines
bounds for them, in place of Definition 26.1 and the start of Section 27.5. Each is defined by the recursion that the
reduction needs, and the lemmas are the inequalities of `Setting.Graded`, which correspond to Lemma 26.2. The
definitions are irreducible, so that Lean never tries to evaluate numbers of this size. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Sig

/-- The number of the last pass. -/
irreducible_def R (lemma := R_eq) : ℕ := 33

/-- The bound dg_i on the number of vertices of a monomial that are open at pass `i`. -/
irreducible_def sN (i : ℕ) : ℕ := i.rec (2 ^ (R + 1)) fun _ n => 3 * n + 6

theorem sN_zero : 2 ^ (R + 1) ≤ sN 0 := (sN_def 0).ge

theorem sN_succ (i : ℕ) : 3 * sN i + 6 ≤ sN (i + 1) := by
  rw [sN_def, sN_def]

/-- The bound dg on the number of open vertices at all passes. -/
abbrev s : ℕ := sN R

/-- The bound n_c on the number of literals in a core. -/
irreducible_def nC : ℕ := (s + 2) * 44 + 63

/-- The inequality that the reduction asks of n_c. The number 42 is the term width of the generator family. -/
theorem le_nC : (s + 2) * (42 + 2) + 21 + 42 ≤ nC := nC_def.ge

/-- The term width W°_i of the two terms β and μ in the header of an unknown term of pass `i`. -/
irreducible_def wB (i : ℕ) : ℕ := i.rec (nC + 43) fun _ n => 2 * n + (s + 1) * 132 + 2 * nC + 42

theorem wB_zero : nC + 42 + 1 ≤ wB 0 := (wB_def 0).ge

/-- In one pass the terms β and μ may double in width and gain a constant number of literals. -/
theorem wB_succ (i : ℕ) : 2 * wB i + (s + 1) * (3 * 42 + 6) + 2 * nC + 42 ≤ wB (i + 1) := by
  rw [wB_def, wB_def]

/-- The term width that the carriers of unknown terms reach at pass `i`, on a track that receives lists of term width
`a`. -/
def carrierWidth (a i : ℕ) : ℕ := i.rec (a + wB 0) fun j n => 2 * ((s + 1) * n) + wB (j + 1) + 2 * nC + 2

private theorem carrierWidth_succ (a i : ℕ) :
    carrierWidth a (i + 1) = 2 * ((s + 1) * carrierWidth a i) + wB (i + 1) + 2 * nC + 2 := rfl

private theorem carrierWidth_mono (a : ℕ) : Monotone (carrierWidth a) := monotone_nat_of_le_succ fun i => by
  have : _ ≤ (s + 1) * _ := Nat.le_mul_of_pos_left (carrierWidth a i) (Nat.succ_pos s)
  rw [carrierWidth_succ]
  omega

private theorem le_carrierWidth (a i : ℕ) : a ≤ carrierWidth a i :=
  (Nat.le_add_right a _).trans (carrierWidth_mono a i.zero_le)

/-- The term width W°(h, i) of the carriers of unknown terms on the track `h` at pass `i`. The track of the inputs
starts above the final width of the other tracks. -/
irreducible_def wD (h : Fam R) (i : ℕ) : ℕ := carrierWidth (if h = .inp then carrierWidth 0 (R + 1) else 0) i

/-- The term width W(h, i) of the contents on the track `h` at pass `i`. -/
irreducible_def W (h : Fam R) (i : ℕ) : ℕ := (s + 1) * wD h i

theorem wB_le (h : Fam R) (i : ℕ) : wB i ≤ wD h i := by
  rw [wD_def]
  cases i
  exacts [Nat.le_add_left .., le_add_right (le_add_right (Nat.le_add_left ..))]

/-- A content has room for the carriers of dg + 1 unknown terms. -/
theorem W_ge (h : Fam R) (i : ℕ) : (s + 1) * wD h i ≤ W h i := (W_def h i).ge

theorem wD_mono (h : Fam R) : Monotone (wD h) := fun i j le => by
  rw [wD_def, wD_def]
  exact carrierWidth_mono _ le

/-- A carrier of the next pass has room for two contents, two cores and two more literals. -/
theorem le_wD_succ (h : Fam R) (i : ℕ) : 2 * W h i + 2 * nC + 2 ≤ wD h (i + 1) := by
  rw [W_def, wD_def, wD_def]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_right ..) _) _

/-- The track of the inputs has room for the final lists of every other track. -/
theorem wD_le_inp (h : Fam R) (ne : h ≠ .inp) (i : ℕ) : wD h (R + 1) ≤ wD .inp i := by
  rw [wD_def, wD_def, ite_eq_right ne, ite_eq_left rfl]
  exact le_carrierWidth ..

/-- The term width wt of the output grids, which bounds all the W(h, i). -/
irreducible_def wt : ℕ := W .inp (R + 1)

theorem W_le (h : Fam R) (i : ℕ) (hi : i ≤ R + 1) : W h i ≤ wt := by
  rw [wt_def, W_def, W_def]
  refine Nat.mul_le_mul_left _ ((wD_mono h hi).trans ?_)
  by_cases e : h = .inp
  exacts [e ▸ le_rfl, wD_le_inp h e _]

/-- The constant n_s of Definition 24.5. It bounds the terms that are intersected with grids in sheet-feasible sets. -/
irreducible_def nS : ℕ := wB 1

theorem wB_le_nS : wB 1 ≤ nS := nS_def.ge

theorem le_nS : 2 * nC + 2 ≤ nS := (le_trans (by omega) (wB_succ 0)).trans wB_le_nS

/-- The bound n_b on the number of literals in a base term. -/
irreducible_def nB : ℕ := 42

theorem le_nB : 42 ≤ nB := nB_def.ge

/-- The constants of Definition 24.5, with `nK` kinds of noise products. -/
@[reducible] def consts (nK : ℕ) : Consts :=
  ⟨R, W, wt, nS, nC, nK, nB, R_eq.ge, W_le, le_nS, le_trans (by decide) le_nB⟩

/-- The bound n_P on the number of neutral literals in a base datum. It leaves room for a term of the coins and the
literals of the two cuts. -/
def nP : ℕ := (consts 0).n₀ + 2

/-- The constant κ: the set system must have large intersections for all consistent terms of this many literals. -/
def ka : ℕ := nP + 2 * nB + 24 + 2 * (consts 0).n₀

/-- The height of the sharings. The filtration of the set system has length `ht + 1`. -/
def ht : ℕ := 2 * ka + 1

/-- The number n_R: every consistent term of this many literals must be satisfied by some reference label. -/
def nR : ℕ := 4 * Fintype.card (Fam R) * (R + 1) * wt

end Pke.IndependentFactors.Sig
