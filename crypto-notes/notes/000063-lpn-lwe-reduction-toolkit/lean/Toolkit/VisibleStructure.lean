import Toolkit.VisibleStructure.DigitMatrix.Digits
import Toolkit.VisibleStructure.FastReduction.DrawSolution
import Toolkit.VisibleStructure.SymmetricBlocks.Converse
import Toolkit.VisibleStructure.SymmetricBlocks.CountRelations
import Toolkit.VisibleStructure.SymmetricBlocks.FurtherRows
/-!
# Section 8: visible structure in the matrix

Both reductions of this section factor the given matrix as `A = M X`, where `M` has the required shape and `X` has a left
inverse, and move `X` into the secret. That this gives a reduction is shown once, in `VisibleStructure/Factoring.lean`.
It remains only to give `M` the right distribution.
-/
namespace Toolkit
noncomputable section
open Classical Law Matrix Factoring

/-! ## Small entries

Write each entry of `A` in base `β`. The digits form `M`, and `X` is the fixed matrix that adds them up again. -/

namespace DigitMatrix
variable {B : Operations} {q β ℓ m n c : ℕ} [NeZero q] [NeZero β]

variable (β ℓ) in
/-- The matrix `A` with each entry replaced by its `ℓ` digits in base `β`. -/
def inDigits (A : Matrix (Fin m) (Fin n) (ZMod q)) : Matrix (Fin m) (Fin (n * ℓ)) (ZMod q) :=
  of fun i k => (rowDigits β ℓ (A i) k : ℕ)

variable (q β ℓ n) in
/-- The matrix `X = I ⊗ (1, β, …, β ^ (ℓ - 1))ᵀ`. -/
def powers : Matrix (Fin (n * ℓ)) (Fin n) (ZMod q) :=
  of fun k j => if (finProdFinEquiv.symm k).1 = j then (β : ZMod q) ^ (finProdFinEquiv.symm k).2.val else 0

/-- **The digits factor the matrix.** In particular, the digits of the identity matrix are a left inverse of `X`. -/
theorem inDigits_mul (hq : q = β ^ ℓ) (A : Matrix (Fin m) (Fin n) (ZMod q)) : inDigits β ℓ A * powers q β ℓ n = A := by
  ext i j
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp]
  simp only [inDigits, powers, rowDigits, of_apply, Equiv.symm_apply_apply]
  simpa [Fintype.sum_prod_type] using sum_digits hq (A i j)

/-- **The digits of a uniform matrix are independent and uniform**, because writing a row in digits is a bijection. -/
theorem inDigits_uniform (hq : q = β ^ ℓ) :
    (unif (Matrix (Fin m) (Fin n) (ZMod q))).map (inDigits β ℓ) = digitMatrix q β m (n * ℓ) := by
  have entry : inRing (ZMod q) (interval 0 β) = law fun digit : Fin β => ((digit : ℕ) : ZMod q) :=
    Law.ext' fun f => by simp [inRing, interval]
  have row : (law fun (a : Fin n → ZMod q) k => ((rowDigits β ℓ a k : ℕ) : ZMod q))
      = (inRing (ZMod q) (interval 0 β)).iid (Fin (n * ℓ)) := by
    rw [entry, iid, ← law_pi_eq_pi, ← law_comp (law_bijective (rowDigits_bijective hq))]
  exact (law_pi_eq_pi _).trans (congrArg (iid · (Fin m)) row)

omit [NeZero q] in
/-- Each digit takes one extraction and one write. -/
theorem inDigits_program (extracts : ExtractsDigits B q β c) :
    Computes B (inDigits β ℓ : Matrix (Fin m) (Fin n) (ZMod q) → _) (m * (n * ℓ * (c + 1) + 1)) := by
  have entry (i : Fin m) (k : Fin (n * ℓ)) := Program.call (extracts (finProdFinEquiv.symm k).2)
    ((Computes.id (X := Matrix (Fin m) (Fin n) (ZMod q))).entry (i := i) (j := (finProdFinEquiv.symm k).1))
  exact (Computes.matrix (f := (inDigits β ℓ : Matrix (Fin m) (Fin n) (ZMod q) → _)) entry).le (by cost)

/-- For decision and for search: this factoring never fails, so nothing is lost. -/
theorem noisy_equations [Arith B (ZMod q)] (hq : q = β ^ ℓ) (extracts : ExtractsDigits B q β c)
    (χ : Law (Fin m → ZMod q)) :
    ReducesBoth B (Plain _ n m χ) ⟨digitMatrix q β m (n * ℓ), unif _, χ⟩ ((m + n + 1) * (n + 1) * (ℓ + 1) * (c + 11))
      fun ε => ε := by
  let factors (A : Matrix (Fin m) (Fin n) (ZMod q)) : Factors (ZMod q) (Fin m) (Fin n) (Fin (n * ℓ)) :=
    (inDigits β ℓ A, powers q β ℓ n, inDigits β ℓ 1)
  have right (A) : IsFactoring A (factors A) := ⟨inDigits_mul hq 1, inDigits_mul hq A⟩
  have factoring : FactorsInto (fun A => pure (factors A)) (unif _) (digitMatrix q β m (n * ℓ)) 1 0 := fun F _ => by
    simp only [← inDigits_uniform hq, ex_pure', ex_map, ind_pos (right _), one_mul]
    exact (abs_eq_zero.2 (sub_self _)).le
  have program : Computes B factors _ := (inDigits_program extracts).pair Computes.const
  exact (factoring.reduces one_pos (fun A => by simpa using right A) program (Computes.const (y := true)) χ).round
    (by cost) fun ε _ => by simp

/-- For a short vanishing combination of the rows: `zᵀ M = 0` implies `zᵀ A = 0`. -/
theorem short_combination (hq : q = β ^ ℓ) (extracts : ExtractsDigits B q β c) (b : ℕ) :
    Reduces B (SIS (unif (Matrix (Fin m) (Fin n) (ZMod q))) b).adv (SIS (digitMatrix q β m (n * ℓ)) b).adv
      1 1 (m * (n * ℓ * (c + 1) + 1)) fun ε => ε := by
  refine .one (.ask (inDigits_program extracts)) fun D ε small => le_trans ?_ small
  simp only [← inDigits_uniform hq, Search.adv, SIS, ex_map]
  refine ex_mono _ fun A => pr_mono _ fun z ⟨nonzero, short, vanishes⟩ => ⟨nonzero, short, ?_⟩
  rw [← inDigits_mul hq A, ← vecMul_vecMul, vanishes, zero_vecMul]

end DigitMatrix

/-- **Theorem 8.1.** -/
theorem digit_matrix : DigitMatrix := by
  intro B q β ℓ n m b c _ _ _ χ hq extracts
  exact ⟨DigitMatrix.noisy_equations hq extracts χ, (DigitMatrix.short_combination hq extracts b).cost (by cost)⟩

/-- The numerical case. A digit is read from a table of `2 ^ 15` entries. -/
theorem digit_matrix_sized : DigitMatrix.Sized := fun B _ =>
  (digit_matrix B (2 ^ 15) 2 15 640 19200 0 (2 ^ 15 + 2) _ rfl fun _ => (Computes.tableCell _).le (by simp)).1.cost
    (by decide)

/-! ## Two symmetric blocks

Now `X` depends on `A`. Let `A₁` and `A₂` be the first two blocks of `n` rows of `A`, which has `d = n - g` columns.

* Step 1 (`LinearSystem.lean`). For a left-invertible `X`, there are symmetric `Sᵢ` with `Aᵢ = Sᵢ X` exactly when both
  `Xᵀ Aᵢ` are symmetric. This is a homogeneous linear system for `X`, with more unknowns than equations.
* Step 2 (`IdealExperiment.lean`, `DrawFactors.lean`). Drawing a uniform solution `X`, and then uniform `Sᵢ`, is the same as
  drawing them independently and putting `Aᵢ = Sᵢ X`, if `X` is left-invertible and the equations are independent.
* Step 3 (`Relations.lean`, `CountRelations.lean`). The equations are rarely dependent. -/

namespace SymmetricBlocks
variable {B : Operations} {R : Type} [CommRing R] [Finite R] {ρ n d g t c : ℕ} (res : LocalWithResidue R ρ)
include res

omit [Finite R] in
theorem inv_pow_le {j k : ℕ} (h : j ≤ k) : (ρ : ℝ)⁻¹ ^ k ≤ 2⁻¹ ^ j :=
  (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) res.two_le) _).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)

/-- **Step 3: the equations are rarely dependent.** Sum the expected numbers of relations over the ranks `j ≥ 2`. -/
theorem rarely_dependent (two_le : 2 ≤ g) (hn : n = d + g) : dependence R n d ≤ 8 * (ρ : ℝ)⁻¹ ^ (2 * g + 2) := by
  have small : (ρ : ℝ)⁻¹ ^ (g + 1) ≤ 2⁻¹ ^ 3 := inv_pow_le res (by omega)
  obtain ⟨K, _, _, φ, size, onto, units⟩ := res.exists_field
  calc dependence R n d
    _ = dependence K n d := dependence_residue onto units
    _ ≤ 2 * (unif (Blocks K n d)).ex relations := dependence_le_relations
    _ ≤ 7 * ∑ j ∈ Finset.Ico 2 (2 * d + 1), ((ρ : ℝ)⁻¹ ^ (g + 1)) ^ j := by
      rw [← size]; linarith [ex_relations_le (K := K) hn]
    _ ≤ 7 * (((ρ : ℝ)⁻¹ ^ (g + 1)) ^ 2 / (1 - (ρ : ℝ)⁻¹ ^ (g + 1))) :=
      mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by positivity) (by linarith)) (by norm_num)
    _ ≤ 8 * (ρ : ℝ)⁻¹ ^ (2 * g + 2) := by
      rw [show 2 * g + 2 = (g + 1) * 2 by ring, pow_mul, ← mul_div_assoc, div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left small (sq_nonneg ((ρ : ℝ)⁻¹ ^ (g + 1)))]

variable [Arith B R] (inverts : Inverts B R c) (χ : Law (Fin (2 * n + t) → R))
include inverts

/-- **From solutions to a reduction.** Given a program that draws `X`, draw the symmetric blocks and the further rows, and
move `X` into the secret. The advantage is scaled by the probability that `X` is left-invertible. -/
theorem DrawsSolutions.reduces [NeZero n] {draw : Blocks R n d → Law (Mat R n d)} {δ : ℝ} {steps : ℕ}
    (close : DrawsSolutions draw δ) (program : Program B draw steps) (hn : n = d + g) :
    ReducesBoth B (Plain R d _ χ) ⟨symmetricBlocks R n t, unif _, χ⟩ (steps + 300 * (n + 1) ^ 2 * (n + t + c + 1))
      fun ε => (ε + δ) / spanProbability ρ d g := by
  have factors := findsFactors_withRows t (close.findsFactors res inverts program hn)
  rw [withRows_uniform, withRows_symmetricPair] at factors
  exact (factors.reduces (fullRank_pos res.one_lt d g) χ).cost (by subst hn; unfold inverseSteps; cost)

/-- **The converse.** Symmetric blocks factor through a matrix with `g` more columns, which is nearly uniform by the same
count. -/
theorem converse (two_le : 2 ≤ g) (few : g ≤ n) :
    ReducesBoth B ⟨symmetricBlocks R n t, unif _, χ⟩ (Plain R (n + g) _ χ) (600 * (n + 1) ^ 2 * (n + t + c + 1))
      fun ε => ε + 2 * (ρ : ℝ)⁻¹ ^ g := by
  have : NeZero (n + g) := ⟨by omega⟩
  have factors := findsFactors_withRows t (findsFactors_converse (d := n) (g := g) res inverts rfl)
  rw [withRows_uniform, withRows_symmetricPair] at factors
  have dependent : 2 * dependence R (n + g) n ≤ (ρ : ℝ)⁻¹ ^ g := by
    have rare := rarely_dependent (d := n) res two_le rfl
    rw [show 2 * g + 2 = g + (g + 2) by ring, pow_add] at rare
    linarith [mul_le_mul_of_nonneg_left (inv_pow_le res (by omega : 4 ≤ g + 2)) (by positivity : 0 ≤ (ρ : ℝ)⁻¹ ^ g)]
  have leftInvertible : 1 - rankDeficit ρ g ≤ spanProbability ρ n g := le_fullRank res.two_le n g
  refine (factors.reduces one_pos χ).round ?_ fun ε _ => by linarith [rankDeficit_le res g]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le few
  unfold inverseSteps; cost

end SymmetricBlocks

open SymmetricBlocks in
/-- **Theorem 8.2.** -/
theorem symmetric_blocks : SymmetricBlocks := by
  intro B R _ _ _ ρ n t g c χ res two_le few inverts
  have : NeZero n := ⟨by omega⟩
  have : NeZero (n - g) := ⟨by omega⟩
  have hn : n = n - g + g := by omega
  obtain ⟨draw, program, close⟩ := drawSolution_program res inverts (Nat.sub_le n g)
  refine ⟨(close.reduces res inverts χ program hn).round (by cost) fun ε _ => ?_,
    (converse res inverts χ two_le few.le).decision⟩
  exact div_le_div_of_nonneg_right (add_le_add le_rfl (rarely_dependent res two_le hn)) (fullRank_pos res.one_lt _ _).le

/-- The modulus of the numerical cases is a prime. -/
theorem SymmetricBlocks.local_65521 : LocalWithResidue (ZMod 65521) 65521 := residue_zmod (by norm_num) 0 rfl

/-- The numerical case, with `g = 4`. An inverse is read from a table. -/
theorem symmetric_blocks_sized : SymmetricBlocks.Sized := fun B _ => by
  have res := SymmetricBlocks.local_65521
  refine (symmetric_blocks B _ 65521 1024 8 4 _ _ res (by omega) (by omega) inverse_table).1.round
    (by simp only [Nat.card_zmod]; decide) fun ε nonneg => ?_
  refine (div_le_mul (L := 1.001) (by norm_num) (le_trans (by norm_num) (le_fullRank res.two_le _ 4)) _
    (by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (by norm_num)

/-! ## A faster reduction to the same target

The reduction above solves a linear system in about `n²` unknowns, which takes about `n⁶` steps. Only that step changes. The
system comes down to one Sylvester equation, which takes about `n³` steps (`FastReduction/DrawSolution.lean`). That method
can fail, and a few more unknowns make this rare. -/

open SymmetricBlocks in
/-- The same target from dimension 1014. Here `g = 10`. Completing the first block to an invertible matrix is retried up
to 9 times. The Sylvester equation is solved from the rows of `G, G F, …, G F ^ 102`, which are enough to span. -/
theorem symmetric_blocks_fast : SymmetricBlocks.Fast := fun B _ inverts => by
  have res := local_65521
  have split : Fin 1014 ⊕ Fin 10 ≃ Fin 1024 := finSumFinEquiv
  obtain ⟨inverse, finds, inverseProgram⟩ := leftInverse_program (Fin 103 × Fin 10) (Fin 1014) res inverts
  simp only [Fintype.card_prod, Fintype.card_fin] at inverseProgram
  have close := (drawFast_close split 9 finds).mono (δ' := 15 / 16 * 2⁻¹ ^ 140) <|
    (add_le_add (mul_le_mul_of_nonneg_left (failure_le split 9 res (by omega) (by omega)) zero_le_two)
      (rarely_dependent (g := 10) res (by omega) rfl)).trans (by norm_num [rankDeficit])
  refine (close.reduces (g := 10) (t := 8) res inverts _ (drawFast_program split 9 res inverts inverseProgram) rfl).round
    (by decide) fun ε nonneg => ?_
  refine (div_le_mul (L := 1.001) (by norm_num) (le_trans (by norm_num) (le_fullRank res.two_le _ 10)) _
    (by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (by norm_num)

end
end Toolkit
