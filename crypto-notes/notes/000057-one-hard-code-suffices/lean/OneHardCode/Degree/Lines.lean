import Shared.Complexity.Math.F2
import Shared.Algebra.Fields.Defs
import Shared.Algebra.Fields.Basic
import Shared.Algebra.Polynomial.Lagrange
import Shared.LinearAlgebra.Subspaces

/-!
# Reading a table along a random line

Extend a table to a polynomial of low degree over a small field. A polynomial of low degree sums to zero over a line, so each entry
of the table is the sum of the values at the other points of any line through it. For a random line, each of those points is
uniform. The paper makes this argument in each of Lemmas 10.3, 15.7 and 17.3.
-/

noncomputable section
namespace OneHardCode
open Complexity Module Polynomial Fintype

/-- A linear code for tables indexed by `X`, with `weight y` as the codeword of the `y`-th unit vector. For every direction `v`,
entry `x` of the table is the sum of the symbols at the points `place x + scale ζ v`. -/
structure SmoothCode (X : Type) [AddCommGroup X] [DecidableEq X] : Type 1 where
  (Point Query : Type)
  [group : AddCommGroup Point]
  [points : Fintype Point]
  [queries : Fintype Query]
  place : X →+ Point
  scale : Query → Point ≃ Point
  weight : X → Point → F2
  decodes : ∀ x y v, ∑ ζ, weight y (place x + scale ζ v) = if x = y then 1 else 0

attribute [instance] SmoothCode.group SmoothCode.points SmoothCode.queries

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- A product of `h` polynomials of degree at most `d`, one in each coordinate, sums to zero over every line. -/
theorem sum_line_eq_zero {K : Type} [Field K] [Fintype K] {h d : ℕ} (q : Fin h → K[X]) (low : ∀ j, (q j).natDegree ≤ d)
    (large : h * d < card K - 1) (a v : Fin h → K) : ∑ ζ : K, ∏ j, (q j).eval (a j + ζ * v j) = 0 := by
  obtain ⟨line, degree, value⟩ : ∃ line : K[X], line.natDegree ≤ h * d ∧ ∀ ζ, ∏ j, (q j).eval (a j + ζ * v j) = line.eval ζ := by
    refine ⟨∏ j, (q j).comp (C (v j) * X + C (a j)), (natDegree_prod_le _ _).trans ?_, fun ζ => ?_⟩
    · exact (Finset.sum_le_sum fun j _ => natDegree_comp_le.trans (Nat.mul_le_mul (low j) natDegree_linear_le)).trans (by simp)
    · simp only [eval_prod, eval_comp, eval_add, eval_mul, eval_C, eval_X, mul_comm ζ, add_comm (a _)]
  simp only [value, eval_eq_sum_range (p := line)]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one, mul_zero]
  have := Finset.mem_range.1 hi
  omega

/-- The low-degree extension in `h` variables over the field with `2 ^ r` elements. Each variable holds `l` bits of the index. -/
theorem exists_lowDegreeExtension {l h r : ℕ} (bits : card ι ≤ h * l) (digit : l ≤ r) (large : h * 2 ^ l < 2 ^ r - 1) :
    ∃ code : SmoothCode (ι → F2), card code.Point = 2 ^ (r * h) ∧ card code.Query ≤ 2 ^ r := by
  classical
  have pos : r ≠ 0 := by rintro rfl; simp at large
  obtain ⟨K, _, _, _, rank, size⟩ : ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Module F2 K),
      finrank F2 K = r ∧ card K = 2 ^ r :=
    ⟨GaloisField 2 r, inferInstance, inferInstance, inferInstance, GaloisField.finrank 2 pos, GaloisField.fintype_card 2 r pos⟩
  obtain ⟨embed, distinct⟩ := (finrank_le_iff_exists_linearMap (R := F2) (M := Fin l → F2) (M' := K)).1
    (by simpa [rank] using digit)
  obtain ⟨spread, injective⟩ := (finrank_le_iff_exists_linearMap (R := F2) (M := ι → F2) (M' := Fin h × Fin l → F2)).1
    (by simpa using bits)
  obtain ⟨pr, one, -⟩ := Submodule.exists_dual_eq_one_of_notMem (S := (⊥ : Submodule F2 K)) (v := 1) (by simp)
  let digits (x : ι → F2) (j : Fin h) : Fin l → F2 := fun i => spread x (j, i)
  let q (y : ι → F2) (j : Fin h) : K[X] := Lagrange.basis Finset.univ embed (digits y j)
  have interpolates (x y) : ∏ j, (q y j).eval (embed (digits x j)) = if x = y then 1 else 0 := by
    split_ifs with same
    · exact Finset.prod_eq_one fun j _ => same ▸ Lagrange.eval_basis_self distinct.injOn (Finset.mem_univ _)
    · obtain ⟨⟨j, i⟩, differ⟩ := Function.ne_iff.1 (injective.ne same)
      exact Finset.prod_eq_zero (Finset.mem_univ j)
        (Lagrange.eval_basis_of_ne (fun e => differ (congrFun e i).symm) (Finset.mem_univ _))
  refine ⟨{
    Point := Fin h → K
    Query := {ζ : K // ζ ≠ 0}
    place := .mk' (fun x j => embed (digits x j)) fun x y => funext fun j => by
      simp only [digits, map_add spread]; exact map_add embed _ _
    scale := fun ζ => MulAction.toPerm (Units.mk0 ζ.1 ζ.2)
    weight := fun y u => pr (∏ j, (q y j).eval (u j))
    decodes := fun x y v => ?_ }, ?_, (card_subtype_le _).trans size.le⟩
  · have zero := congrArg pr (sum_line_eq_zero (d := 2 ^ l) (q y)
      (fun j => (Lagrange.natDegree_basis distinct.injOn (Finset.mem_univ _)).le.trans (by simp)) (size ▸ large)
      (fun j => embed (digits x j)) v)
    rw [Fintype.sum_eq_add_sum_subtype_ne _ 0] at zero
    simp only [zero_mul, add_zero, interpolates, map_add, map_sum, map_zero, apply_ite pr, one] at zero
    exact (CharTwo.add_eq_zero.1 zero).symm
  · change card (Fin h → K) = _
    simp [size, pow_mul]

/-- Tables with `p` index bits have a smooth code with at most `2p` index bits, and polynomially many queries in `p`. -/
theorem exists_smoothCode {p : ℕ} (large : 2 ^ 7 ≤ p) (bits : card ι ≤ p) :
    ∃ code : SmoothCode (ι → F2), card code.Point ∣ 2 ^ (2 * p) ∧ card code.Query ≤ p ^ 4 := by
  obtain ⟨L, seven, lower, upper⟩ : ∃ L, 7 ≤ L ∧ 2 ^ L ≤ p ∧ p < 2 ^ (L + 1) :=
    ⟨Nat.log 2 p, Nat.le_log_of_pow_le one_lt_two large, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self one_lt_two p⟩
  have short : 12 * L ≤ 2 ^ L := by
    clear lower upper
    induction L, seven using Nat.le_induction with
    | base => norm_num
    | succ L _ _ => omega
  have split := Nat.div_add_mod p (2 * L)
  have rest := Nat.mod_lt p (show 0 < 2 * L by omega)
  generalize p / (2 * L) = h at split
  have few : 14 * h ≤ 2 * L * h := Nat.mul_le_mul_right h (by omega)
  have pos := Nat.two_pow_pos (2 * L)
  have room := Nat.mul_le_mul_right (2 ^ (2 * L)) (show h + 1 + 2 ≤ 2 ^ L by omega)
  rw [← pow_add, add_mul, show L + 2 * L = 3 * L by omega] at room
  obtain ⟨code, points, queries⟩ := exists_lowDegreeExtension ι (l := 2 * L) (h := h + 1) (r := 3 * L)
    (by nlinarith) (by omega) (by omega)
  refine ⟨code, points ▸ pow_dvd_pow 2 (by nlinarith [Nat.zero_le (p % (2 * L))]), queries.trans ?_⟩
  rw [mul_comm, pow_mul]
  exact (Nat.pow_le_pow_left lower 3).trans (Nat.pow_le_pow_right (by omega) (by omega))

end OneHardCode
