import Tanner.Series.Excess
import Tanner.Series.Products

/-!
# The price of not commuting

Fix a part `i`. The factors `uᵢ` in a partial product of `W` telescope, at the price of conjugating the other factors.
Conjugating `uⱼ` by `uᵢ (y)` attaches up to `2 rᵢ` powers of `y` to `rⱼ` powers of `xⱼ`. Here `y` is `xᵢ` if `j` comes
after `i`, and `xᵢ ^ q` if it comes before. In both cases the ratio is the slope `bᵢⱼ`.
-/

namespace Tanner
open Finset

variable {s : ℕ}

theorem slope_mul_twist_of_lt (h : Fin s → ℕ) {i j : Fin s} (hij : i < j) :
    slope h i j * twist h j = 2 * twist h i := by
  simp only [slope, twist, ite_eq_left hij, prod_filter, mul_assoc, ← prod_mul_distrib]
  exact congrArg _ (prod_congr rfl fun k _ => by split_ifs <;> omega)

theorem slope_mul_twist_of_gt (h : Fin s → ℕ) {i j : Fin s} (hji : j < i) :
    slope h i j * twist h j = 2 * (twist h i * ∏ k, h k) := by
  simp only [slope, twist, ite_eq_right (lt_asymm hji), prod_filter, mul_assoc, ← prod_mul_distrib]
  exact congrArg _ (prod_congr rfl fun k _ => by split_ifs <;> omega)

namespace Series
open MvPolynomial

variable {F : Type} [Field F] {n : ℕ} {b : Fin s → Fin s → ℕ} {i : Fin s} {D E : ℤ}
  {M M' : Matrix (Fin n) (Fin n) (MvPolynomial (Fin s) F)} {N : Fin s → Matrix (Fin n) (Fin n) F} {h : Fin s → ℕ}

/-- All the entries of `M` have excess at most `D` in `xᵢ`. -/
def EntriesExcess (b : Fin s → Fin s → ℕ) (i : Fin s) (D : ℤ)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin s) F)) : Prop :=
  ∀ a c, HasExcess b i D (M a c)

theorem EntriesExcess.mul (hM : EntriesExcess b i D M) (hM' : EntriesExcess b i E M') :
    EntriesExcess b i (D + E) (M * M') :=
  fun a c => .sum fun k _ => (hM a k).mul (hM' k c)

theorem entriesExcess_const (M : Matrix (Fin n) (Fin n) F) :
    EntriesExcess b i 0 (M.map (algebraMap F (MvPolynomial (Fin s) F))) :=
  fun _ _ => hasExcess_C _

theorem entriesExcess_one : EntriesExcess b i 0 (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin s) F)) := by
  rw [← map_one (algebraMap F (MvPolynomial (Fin s) F)).mapMatrix]
  exact entriesExcess_const 1

theorem EntriesExcess.one_add_smul {y : MvPolynomial (Fin s) F} {C : ℤ} (hM : EntriesExcess b i E M)
    (hy : HasExcess b i D y) (h0 : 0 ≤ C) (hC : D + E ≤ C) : EntriesExcess b i C (1 + y • M) :=
  fun a c => ((entriesExcess_one a c).mono h0).add ((hy.mul (hM a c)).mono hC)

theorem entriesExcess_u {y : MvPolynomial (Fin s) F} {e : ℕ} (hy : HasExcess b i e y) :
    EntriesExcess b i (twist h i * e) (u N h i y) :=
  (entriesExcess_const _).one_add_smul (hy.pow _) (by positivity) (by simp)

variable [Fintype F] (hq : ∏ i, h i = Fintype.card F) (hN : ∀ i, N i * N i = 0)
include hq hN

/-- The powers of `z` in `uⱼ (z)` make up for the powers of `y` that conjugation by `uᵢ (y)` brings in. -/
theorem entriesExcess_conj {j : Fin s} {y z : MvPolynomial (Fin s) F} {e e' : ℕ} (hy : HasExcess b i e y)
    (hz : HasExcess b i (-e') z) (balance : 2 * (twist h i * e) = twist h j * e') :
    EntriesExcess b i 0 (u N h i y * u N h j z * u N h i (-y)) := by
  have : u N h i y * u N h j z * u N h i (-y) =
      1 + z ^ twist h j • (u N h i y * (N j).map (algebraMap F _) * u N h i (-y)) := by
    rw [u.eq_1 N h j, mul_add, add_mul, mul_one, u_mul hq hN, add_neg_cancel, u_zero N hq, Matrix.mul_smul,
      Matrix.smul_mul]
  rw [this]
  refine (((entriesExcess_u hy).mul (entriesExcess_const _)).mul (entriesExcess_u hy.neg)).one_add_smul (hz.pow _)
    le_rfl ?_
  zify at balance
  linarith

/-- A product can be conjugated factor by factor. -/
theorem entriesExcess_conj_prod {y : MvPolynomial (Fin s) F}
    {l : List (Matrix (Fin n) (Fin n) (MvPolynomial (Fin s) F))}
    (hl : ∀ M ∈ l, EntriesExcess b i 0 (u N h i y * M * u N h i (-y))) :
    EntriesExcess b i 0 (u N h i y * l.prod * u N h i (-y)) := by
  refine List.prod_induction (fun M => EntriesExcess b i 0 (u N h i y * M * u N h i (-y))) (fun M M' hM hM' => ?_) ?_ hl
  · have cancel (A) : u N h i (-y) * (u N h i y * A) = A := by
      rw [← mul_assoc, u_mul hq hN, neg_add_cancel, u_zero N hq, one_mul]
    simpa only [mul_assoc, cancel, add_zero] using hM.mul hM'
  · simpa only [mul_one, u_mul hq hN, add_neg_cancel, u_zero N hq] using entriesExcess_one

/-- The matrix `C (x) = uᵢ (xᵢ ^ q) B (x) uᵢ (-xᵢ)` has no excess in `xᵢ`, and nor has `C (x ^ e)`. -/
theorem entriesExcess_C (i : Fin s) (e : ℕ) :
    EntriesExcess (F := F) (slope h) i 0
      (u N h i ((X i ^ e) ^ Fintype.card F) * B N h (fun j => X j ^ e) * u N h i (-X i ^ e)) := by
  have self (e : ℕ) : HasExcess (F := F) (slope h) i e (X i ^ e) := (hasExcess_X_self.pow e).mono (by simp)
  have other {j : Fin s} (hj : j ≠ i) :
      HasExcess (F := F) (slope h) i (-(slope h i j * e : ℕ)) (X j ^ e - (X j ^ e) ^ Fintype.card F) := by
    have hX : HasExcess (F := F) (slope h) i (-(slope h i j * e : ℕ)) (X j ^ e) :=
      ((hasExcess_X_of_ne hj).pow e).mono (by push_cast; linarith)
    have := Nat.le_mul_of_pos_left (slope h i j * e) (Fintype.card_pos (α := F))
    exact hX.sub ((hX.pow _).mono (by zify at this; push_cast; linarith))
  -- Split the factors of B into those before the ith and those after it.
  obtain ⟨before, after, split⟩ := List.append_of_mem (List.mem_finRange i)
  have sorted := List.pairwise_lt_finRange s
  rw [split, List.pairwise_append, List.pairwise_cons] at sorted
  have first := entriesExcess_conj_prod hq hN (List.forall_mem_map.2 fun j (hj : j ∈ before) =>
    have lt : j < i := sorted.2.2 j hj i List.mem_cons_self
    entriesExcess_conj (j := j) hq hN (self (e * Fintype.card F)) (other lt.ne)
      (by rw [← mul_assoc (twist h j), mul_comm (twist h j), slope_mul_twist_of_gt h lt, hq]; ring))
  have second := entriesExcess_conj_prod hq hN (List.forall_mem_map.2 fun j (hj : j ∈ after) =>
    have lt : i < j := sorted.2.1.1 j hj
    entriesExcess_conj (j := j) hq hN (self e) (other lt.ne')
      (by rw [← mul_assoc (twist h j), mul_comm (twist h j), slope_mul_twist_of_lt h lt]; ring))
  rw [B, split, List.map_append, List.map_cons, List.prod_append, List.prod_cons, sub_eq_neg_add (X i ^ e),
    ← u_mul hq hN]
  simpa only [mul_assoc, pow_mul, add_zero] using first.mul second

/-- After telescoping, a partial product is `uᵢ (-xᵢ ^ q ^ k) C ⋯ C uᵢ (xᵢ)`. Without the first factor, its excess does
not grow with `k`. -/
theorem entriesExcess_partialProduct (i : Fin s) (k : ℕ) :
    EntriesExcess (F := F) (slope h) i (twist h i) (u N h i (X i ^ Fintype.card F ^ k) * partialProduct N h X k) := by
  induction k with
  | zero => simpa [partialProduct] using entriesExcess_u (N := N) (h := h) (e := 1) (hasExcess_X_self (i := i))
  | succ k ih =>
    have cancel (y : MvPolynomial (Fin s) F) (A) : u N h i (-y) * (u N h i y * A) = A := by
      rw [← mul_assoc, u_mul hq hN, neg_add_cancel, u_zero N hq, one_mul]
    simpa only [partialProduct, pow_succ, pow_mul, mul_assoc, cancel, zero_add] using
      (entriesExcess_C hq hN i (Fintype.card F ^ k)).mul ih

end Series

end Tanner
