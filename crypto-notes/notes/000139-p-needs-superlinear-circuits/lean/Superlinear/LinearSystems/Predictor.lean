import Superlinear.LinearSystems.Embedding
import Superlinear.LinearSystems.HighRank
import Superlinear.LinearSystems.ChangeOfBasis
import Superlinear.Quantum.Closure

/-! # A solver gives a predictor (Section 21.3)

The predictor changes the basis of its words, writes down the diagonal, and runs the solver once, on a fixed right-hand
side. Its addresses have `r` digits of `d` bits. Its words have `w` bits, and it widens them to `m` bits.

Three devices of the paper are not needed. The paper adds a uniform offset to the small matrix, but a sum of very many
random matrices of rank one is nearly uniform already. It runs the circuit twice to square its correlation (Step 1),
whereas we square a function of low degree (`LowDegree.lean`). And it draws the sort keys at random and must deal with
ties (Step 4), whereas we may choose the keys. -/

noncomputable section
namespace Superlinear.LinearSystems
open Complexity Finset Matrix

variable {T : Type} [Fintype T] {r d m : ℕ}

/-- Uniform switches and uniform words. -/
def randomBlock (T : Type) [Fintype T] (r d m : ℕ) : Law (Switches T r d × TwoArrays (Position T r d) m) :=
  (unif (Switches T r d)).prod (unif (TwoArrays (Position T r d) m))

/-- With more words than the small matrix has entries, a factor 1/2 for each word pays for guessing the matrix. -/
theorem half_pow_le {words : ℕ} (many : m * m + 4 ≤ words) (c : ℝ) (pos : 0 < c := by norm_num)
    (small : c ≤ 16 := by norm_num) : (1 : ℝ) / 2 ^ words ≤ 1 / c / Fintype.card (Square m) := by
  rw [div_div, card_square]
  push_cast
  refine one_div_le_one_div_of_le (by positivity) (le_trans ?_ (pow_le_pow_right₀ (by norm_num) many))
  rw [pow_add, mul_comm]
  gcongr
  linarith

/-- The small matrix is nearly uniform. This is so for every setting of the switches. -/
theorem nearlyUniform_smallMatrix (many : m * m + 4 ≤ Fintype.card (Position T r d)) :
    NearlyUniform (randomBlock T r d m) fun θ => smallMatrix θ.1 θ.2 := fun Ξ nonzero => by
  have mean (σ : Switches T r d) : ((unif _).ex fun YZ => character Ξ (smallMatrix σ YZ)) =
      (1 / 2 ^ Ξ.rank) ^ Fintype.card (Position T r d) := by
    rw [ex_unif_pair, Law.ex_comm, ← ex_character_randomOuterSum, ex_randomOuterSum]
    exact ex_unif_equiv (Equiv.arrowCongr σ.perm.symm (Equiv.refl (Word m))) fun Z =>
      (unif (Position T r d → Word m)).ex fun Y => character Ξ (outerSum Y Z)
  have small (σ : Switches T r d) :
      |(unif _).ex fun YZ => character Ξ (smallMatrix σ YZ)| ≤ 1 / 2 ^ Fintype.card (Position T r d) := by
    rw [mean, abs_of_nonneg (by positivity), ← _root_.one_div_pow (2 : ℝ) (Fintype.card _)]
    gcongr
    exact le_self_pow₀ (by norm_num) (rank_pos_iff.2 nonzero).ne'
  exact (Law.abs_ex_le_const (unif (Switches T r d)) small).trans (half_pow_le many 2)

/-- The sort key of a position is its digit, padded with zeros. -/
def digitKeys (T : Type) (r d : ℕ) : SortKeys T r d := fun s p b => pad (p.2 s) b

/-- Sort keys without their padding. -/
def unpad (keys : SortKeys T r d) (s : Fin r) (p : Position T r d) (b : Fin d) : F2 := keys s p ⟨b, by omega⟩

omit [Fintype T] in
/-- So the permuted keys, which the predictor sees, are the origins. -/
theorem unpad_digitKeys (σ : Switches T r d) : unpad (fun s p => digitKeys T r d s ((σ s).1.symm p)) = origins σ :=
  funext fun _ => funext fun _ => funext fun b => pad_val _ b

/-- An answer that is right with probability 2/3 has a bias of 1/3 toward the right value `b`. -/
theorem third_le_bias {μ : Law F2} {right : F2 → Prop} {b : F2} (likely : 2 / 3 ≤ μ.pr right)
    (only : ∀ a, right a → a = b) : 1 / 3 ≤ μ.ex bitSign * bitSign b := by
  have : μ.pr right ≤ μ.pr (· = b) := μ.pr_mono only
  rw [← Law.ex_mul_const, μ.ex_bitSign_mul (fun a => a) fun _ => b]
  linarith

/-- A bounded-error quantum circuit of `s` gates, each on `k` qubits, solves the task of Theorem 1.3 at the size
`n`. -/
def HasSolver (k n s : ℕ) : Prop :=
  ∃ solver : Word n × Word n → Law F2,
    HasQuantumCirc k solver s ∧ ∀ x, 2 / 3 ≤ (solver x).pr (FirstCoordinate (hardMatrix n) x)

/-- The gates of the predictor: the solver with a copy of its input, the diagonal, and the change of basis for two
arrays of `cells` bits. -/
def predictorCost (solver n d cells multiplication : ℕ) : ℕ :=
  solver + 2 * n + diagonalCost n d cells + 2 * (multiplication + cells)

/-- **A solver for `Aₙ + diag u` gives a predictor** with a correlation of 1/2 for each word. -/
theorem HasSolver.exists_predictor [Nonempty T] {k n w s cost : ℕ} (h : HasSolver k n s) (hk : 3 ≤ k)
    (fits : Fits n T r d m) (wide : 5 * w + 18 ≤ m) (many : m * m + 4 ≤ Fintype.card (Position T r d))
    (multiply : Multiplies (Position T r d) (Fin m) (Fin m) cost) :
    ∃ guess : PredictorInput T r d w → Law F2,
      HasQuantumCirc k guess (predictorCost s n d (Fintype.card (Position T r d) * m) cost) ∧
      1 / 2 ^ Fintype.card (Position T r d) ≤ butterflyCorrelation (digitKeys T r d) fun x => (guess x).ex bitSign := by
  obtain ⟨solver, circuit, correct⟩ := h
  have hm : 0 < m := by omega
  -- Given the right diagonal, the solver solves the small matrix.
  obtain ⟨diag, rhs, writes, embeds⟩ := fits.exists_system hm
  let bias (y : Word m) (σ : Switches T r d) (YZ : TwoArrays (Position T r d) m) : ℝ :=
    (solver (diag (origins σ, YZ), rhs y)).ex bitSign
  have bounded (y σ YZ) : |bias y σ YZ| ≤ 1 := Law.abs_ex_le_const _ fun a => (abs_bitSign a).le
  have solves (σ YZ x) (unit : IsUnit (smallMatrix σ YZ)) :
      1 / 3 ≤ bias (smallMatrix σ YZ *ᵥ x) σ YZ * bitSign (x ⟨0, hm⟩) :=
    third_le_bias (correct _) (embeds σ YZ x unit)
  -- So on some right-hand side `y`, it is correlated with a form `Ξ` of high rank in the entries of that matrix.
  obtain ⟨y, Ξ, rank, correlated⟩ := exists_high_rank (fun y θ => bias y θ.1 θ.2) (nearlyUniform_smallMatrix many) wide
    (fun y θ => bounded y θ.1 θ.2) fun θ => solves θ.1 θ.2
  -- After a change of basis, the form is the inner product.
  obtain ⟨long, widens, predicts⟩ :=
    exists_change_of_basis (unif (Switches T r d)) (fun σ => σ.perm) (bias y) rank multiply
  refine ⟨fun x => solver (diag (unpad x.1, long x.2), rhs y), ?size, ?correlation⟩
  case size =>
    have reads : IsProj (unpad (T := T) (r := r) (d := d)) := by unfold unpad; fun_prop
    have describes : HasCirc (fun x : PredictorInput T r d w => (unpad x.1, long x.2)) _ :=
      ((reads.comp IsProj.id.fst).hasCirc (s := 0)).prodMk (widens.comp_proj IsProj.id.snd)
    refine (circuit.comp hk ((writes.comp describes).prodMk ((IsProj.const (rhs y)).hasCirc (s := 0)))).mono ?_
    simp only [predictorCost, len_prod, len_word]
    omega
  case correlation =>
    simp only [butterflyCorrelation, unpad_digitKeys]
    exact (half_pow_le many 12).trans (correlated.trans predicts)

end Superlinear.LinearSystems
