import Superlinear.Statements
import Superlinear.LinearSystems.Parameters

/-! # Harder to solve than to check (Theorem 1.3, Section 21)

Bits are cheaper to permute than words. Let `Y` and `Z` be arrays of words and let `π` be a butterfly permutation. To
write down the small matrix `M = ∑ p, Y p ⊗ Z (π p)`, a circuit would have to permute words. To apply `M` to a vector,
it permutes only one column of bits. So `M x = y` is part of a sparse system that is not much larger than `Y` and `Z`.

| The system | Theorem | Files in `LinearSystems/` |
|-|-|-|
| a sorting network on the digits sets the switches for `π` | `route_layer` | `Switches` |
| a grid of equations contains `M x = y` | `Grid.contains` | `Systems`, `Grid`, `GridSystem` |
| a system with three ones in a row contains the grid | `HasDegree.contains` | `Sparsify`, `SparseSolutions` |
| one matrix serves all word lengths | `Fits.exists_system` | `HardMatrix`, `Embedding` |

A circuit that solves the system need not write down `M`. But its answer must be correlated with a linear form of high
rank in the entries of `M`, and after a change of basis such a form is the parity that no small circuit can predict.

| The lower bound | Theorem | Files in `LinearSystems/` |
|-|-|-|
| functions of low degree in `M` cannot solve | `lt_of_solves` | `Characters`, `RankDegree`, `LowDegree` |
| a solver is correlated with a form of high rank | `exists_high_rank` | `HighRank` |
| many words change their basis cheaply | `tall_multiplication` | `BilinearAlgorithm`, `TallMatrices` |
| in the new basis the solver is a predictor | `HasSolver.exists_predictor` | `ChangeOfBasis`, `Predictor` |
| the predictor is small | `predictorCost_le` | `Parameters` |

The idea is the paper's, but the matrix is not the same. The paper has many blocks `M` and asks for a random parity of
the solution. This gives it an exponentially small advantage (Proposition 21.3), which also serves the key exchange of
Remark 21.5. For Theorem 1.3 one block and the first coordinate are enough. -/

noncomputable section
namespace Superlinear
open Complexity Filter Finset Matrix LinearSystems

/-- If words of `w` bits with digits of `d` bits have no predictor, then a solver needs more than `d` gates for each
unknown. -/
theorem LinearSystems.HasSolver.large {k n s e c d w : ℕ} (solver : HasSolver k n s) (hk : 3 ≤ k)
    (cheap : TallProductsAreCheap e c) (sizes : Suitable e c n d w) (hd : d.isPowerOfTwo) (hw : w.isPowerOfTwo)
    (noPredictor : NoQuantumPredictor k 7 d w) : n * d < s := by
  by_contra! small
  -- Fill the system with `t` lists. Their addresses have `r` digits, and their words are widened to `w * d` bits.
  obtain ⟨r, t, grid⟩ := sizes.exists_layout hd hw
  have : Nonempty (Fin t) := ⟨⟨0, Nat.pos_of_isPowerOfTwo grid.lists⟩⟩
  have large := sizes.digit_large
  have wide := grid.wide
  have multiply := cheap d (w * d) (by omega) (by omega) sizes.columns_le_pow _ grid.tall
  -- The solver gives a predictor,
  obtain ⟨guess, circuit, correlated⟩ := solver.exists_predictor hk grid.fits wide grid.many multiply
  rw [grid.words] at circuit correlated
  -- which has `d ^ 6` gates for each bit of the widened words, and so `d ^ 7` for each bit of its own.
  replace circuit : HasQuantumCirc k guess (d ^ 7 * (t * w * 2 ^ w)) :=
    circuit.mono ((predictorCost_le large grid.filled small).trans_eq (by ring))
  have impossible := noPredictor (Fin t) r d
  rw [Fintype.card_fin] at impossible
  exact not_lt.2 correlated (impossible grid.lists grid.digits (.inr rfl) _ guess circuit)

/-- **Theorem 1.3** follows from the bound for quantum predictors (Theorem 20.1). -/
theorem solvingIsHard_of_quantumPredictorBound (bound : QuantumPredictorBound) : SolvingIsHard := by
  obtain ⟨δ, hδ, noPredictors⟩ := bound 7
  obtain ⟨e, suitable⟩ := eventually_suitable hδ
  obtain ⟨c, cheap⟩ := tall_multiplication e
  refine ⟨hardMatrix, polyTime_hardMatrix, sparse_hardMatrix, δ / 4, by positivity, fun k => ?_⟩
  -- For large `n`, some lengths `d ≤ w ≤ √(log n)` have no predictor.
  filter_upwards [tendsto_sqrt_log.eventually (noPredictors (k + 3)), suitable c, eventually_logb_rpow_le hδ]
    with n ⟨d, w, hd, hw, long, hdw, short, noPredictor⟩ suitable gain
  have large (s : ℕ) (solver : HasSolver (k + 3) n s) : n * Real.logb 2 n ^ (δ / 4) < s := calc
    _ ≤ (n : ℝ) * d := mul_le_mul_of_nonneg_left (gain.trans long) n.cast_nonneg
    _ < s := by exact_mod_cast solver.large (by omega) cheap (suitable d w long hdw short) hd hw noPredictor
  -- Circuits of both kinds are quantum circuits with gates on `k + 3` qubits.
  refine ⟨fun f s circuit correct => large s ⟨_, .of_hasCirc (by omega) circuit, fun x => ?_⟩,
    fun f s circuit correct => large s ⟨f, circuit.mono_arity (by omega), correct⟩⟩
  rw [Law.pr, Law.ex_pure, ite_eq_left (correct x)]
  norm_num

/-- **Checking is easy.** Five gates compute the left side of an equation, and two more compare it with the right. -/
theorem checking_is_easy : CheckingIsEasy := by
  refine ⟨7, fun n A sparse => ?_⟩
  have row (i : Fin n) : HasCirc (fun z : Word n × Word n × Word n => ((A + diagonal z.1) *ᵥ z.2.2) i) 5 := by
    have ones :
        HasCirc (fun z : Word n × Word n × Word n => ∑ j ∈ univ.filter fun j => A i j ≠ 0, A i j * z.2.2 j) _ :=
      .sum (s := 0) _ fun j _ => (IsProj.const_mul _ (by fun_prop)).hasCirc
    have diagonal : HasCirc (fun z : Word n × Word n × Word n => z.1 i * z.2.2 i) 1 :=
      IsProj.op (· * ·) (by fun_prop) (by fun_prop)
    have few : (univ.filter fun j => A i j ≠ 0).card ≤ 3 := (sparse i).1
    refine ((ones.op (· + ·) diagonal).congr fun z => ?_).mono (by rw [len_F2]; omega)
    rw [add_mulVec, Pi.add_apply, mulVec_diagonal, sum_filter_of_ne fun j _ => left_ne_zero_of_mul]
    rfl
  have equal := (HasCirc.pi_const row).eqTest (IsProj.id.snd.fst.hasCirc (s := 0))
  refine ((HasCirc.of_bits fun _ => equal.congr fun ⟨u, v, x⟩ => ?_).mono (le_of_eq ?_))
  · simp
  · simp only [len_bool, len_fun, len_F2, Fintype.card_fin]
    omega

end Superlinear
