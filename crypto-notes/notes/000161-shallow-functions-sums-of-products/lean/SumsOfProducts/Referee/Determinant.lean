import SumsOfProducts.Knowledge

/-!
# The determinant in Step 1 of Lemma 7.3

A matrix has a known first column `c`. Its other entries are known too, and each is an error, plus an unwanted multiple
of `c`, plus a multiple of `μ` on the diagonal. Column operations remove the multiples of `c` from the determinant. Now
add an indeterminate to `μ`. If the matrix has `2 N` rows, where `N` is a power of two, then one coefficient of the
determinant contains `μ ^ N` and no other positive power of `μ`.
-/

noncomputable section

namespace SumsOfProducts.Referee

open Polynomial Finset

variable {A : Type} [CommRing A] {n : ℕ}

/-- The matrix with the first column `c`, and beside it the entries `E` with `m a * X` added on the diagonal. -/
def bordered (c : Fin (n + 1) → A) (m : Fin n → A) (E : Fin (n + 1) → Fin n → A) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) A[X] :=
  .of fun a => Fin.cons (C (c a)) fun a' => C (if a = a'.succ then m a' else 0) * X + C (E a a')

section

variable (c : Fin (n + 1) → A) (m : Fin n → A) (E : Fin (n + 1) → Fin n → A)

theorem det_bordered : (bordered c m E).det = ∑ π : Equiv.Perm (Fin (n + 1)),
    C (((π.sign : ℤ) : A) * c (π 0)) *
      ∏ a : Fin n, (C (if π a.succ = a.succ then m a else 0) * X + C (E (π a.succ) a)) := by
  simp only [Matrix.det_apply', bordered, Matrix.of_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, map_mul,
    map_intCast, mul_assoc]

theorem natDegree_det_bordered : (bordered c m E).det.natDegree ≤ n := by
  rw [det_bordered]
  refine natDegree_sum_le_of_forall_le _ _ fun π _ => (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  exact (sum_le_sum fun _ _ => natDegree_linear_le).trans (by simp)

theorem coeff_det_bordered : (bordered c m E).det.coeff n = c 0 * ∏ a, m a := by
  have top (p q : Fin n → A) : (∏ a, (C (p a) * X + C (q a))).coeff n = ∏ a, p a := by
    simpa [coeff_C] using
      coeff_prod_of_natDegree_le (s := univ) (fun a => C (p a) * X + C (q a)) 1 fun _ _ => natDegree_linear_le
  rw [det_bordered, finsetSum_coeff]
  simp only [coeff_C_mul, top]
  rw [sum_eq_single 1]
  · simp
  · intro π _ ne
    obtain ⟨a, moved⟩ : ∃ a : Fin n, π a.succ ≠ a.succ := by
      by_contra! fixed
      refine ne (Equiv.ext (Fin.cases ?_ fixed))
      obtain zero | ⟨a, ha⟩ := Fin.eq_zero_or_eq_succ (π 0)
      · exact zero
      · exact absurd (π.injective ((fixed a).trans ha.symm)) (Fin.succ_ne_zero a)
    rw [prod_eq_zero (mem_univ a) (ite_eq_right moved), mul_zero]
  · simp

/-- Column operations remove the multiples of the first column. -/
theorem det_bordered_add (v : Fin n → A) (μ : A) :
    (bordered c m fun a a' => E a a' + (c a * v a' + (if a = a'.succ then m a' else 0) * μ)).det =
      (bordered c m E).det.comp (X + C μ) := by
  rw [← coe_compRingHom_apply, RingHom.map_det, ← Matrix.det_transpose, ← Matrix.det_transpose (RingHom.mapMatrix _ _)]
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 fun a' => C (v a')) 0 rfl fun a' a => ?_
  induction a' using Fin.cases with
  | zero => simp [bordered]
  | succ a' =>
    simp only [bordered, coe_compRingHom, RingHom.mapMatrix_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, add_comp, mul_comp, C_comp, X_comp, C_add, C_mul]
    ring

end

variable [Algebra 𝔽₂ A]

/-- For `e < 2 N` the binomial coefficient `e` choose `N - 1` is odd only at `e = N - 1` and `e = 2 N - 1`. -/
theorem coeff_comp_X_add_C {b k : ℕ} (hk : 2 ^ b = k + 1) {P : A[X]} (degree : P.natDegree ≤ 2 ^ b + k) (μ : A) :
    (P.comp (X + C μ)).coeff k = P.coeff k + μ ^ 2 ^ b * P.coeff (2 ^ b + k) := by
  nontriviality A
  have : CharP A 2 := charP_of_injective_algebraMap' 𝔽₂ 2
  have top (p : ℕ → A) : (∑ e ∈ range (2 ^ b), C (p e) * (X + C μ) ^ e).coeff k = p k := by
    rw [hk, finsetSum_coeff, sum_range_succ, sum_eq_zero fun e he => by
      simp [coeff_C_mul, coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt (mem_range.1 he)]]
    simp [coeff_C_mul, coeff_X_add_C_pow]
  have halves : P.comp (X + C μ) = ∑ e ∈ range (2 ^ b), C (P.coeff e) * (X + C μ) ^ e +
      (X + C μ) ^ 2 ^ b * ∑ e ∈ range (2 ^ b), C (P.coeff (2 ^ b + e)) * (X + C μ) ^ e := by
    rw [comp, eval₂_eq_sum_range' C (n := 2 ^ b + 2 ^ b) (by omega), sum_range_add, mul_sum]
    exact congrArg _ (sum_congr rfl fun e _ => by rw [pow_add]; ring)
  rw [halves, add_pow_char_pow, add_mul, coeff_add, coeff_add, coeff_X_pow_mul', ite_eq_right (by omega), ← C_pow,
    coeff_C_mul, top, top, zero_add]

/-- A product in the determinant has one entry from each column. -/
theorem coeff_det_bordered_mem {U V : Submodule 𝔽₂ A} {c : Fin (n + 1) → A} {m : Fin n → A}
    {E : Fin (n + 1) → Fin n → A} (hc : ∀ a, c a ∈ U) (hm : ∀ a, m a ∈ V) (hE : ∀ a a', E a a' ∈ V) (e : ℕ) :
    (bordered c m E).det.coeff e ∈ U * V ^ n := by
  have product (k) (p q : Fin k → A) (hp : ∀ a, p a ∈ V) (hq : ∀ a, q a ∈ V) (e) :
      (∏ a, (C (p a) * X + C (q a))).coeff e ∈ V ^ k := by
    induction k generalizing e with
    | zero => by_cases zero : e = 0 <;> simp [coeff_one, zero, -Submodule.mem_one, Submodule.one_mem_one]
    | succ k ih =>
      have rest := ih (p ·.succ) (q ·.succ) (fun _ => hp _) fun _ => hq _
      rw [Fin.prod_univ_succ, add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul, pow_succ']
      refine add_mem (Submodule.mul_mem_mul (hp 0) ?_) (Submodule.mul_mem_mul (hq 0) (rest e))
      cases e with
      | zero => simp
      | succ e => rw [coeff_X_mul]; exact rest e
  rw [det_bordered, finsetSum_coeff]
  refine Submodule.sum_mem _ fun π _ => ?_
  rw [coeff_C_mul, ← zsmul_eq_mul]
  refine Submodule.mul_mem_mul (zsmul_mem (hc _) _) (product n _ _ (fun a => ?_) (fun a => hE _ a) e)
  split_ifs
  exacts [hm a, zero_mem V]

/-- If the first column, the diagonal coefficients and the entries are in `S`, then `μ ^ N` times the leading
coefficient is a polynomial in `S`, up to a term that involves only the first column and the errors. -/
theorem pow_mul_mem_of_bordered {b : ℕ} (size : n + 1 = 2 * 2 ^ b) {S U V : Submodule 𝔽₂ A} {c : Fin (n + 1) → A}
    {m v : Fin n → A} {μ : A} (hc : ∀ a, c a ∈ S ⊓ U) (hm : ∀ a, m a ∈ S ⊓ V)
    (entries : ∀ a a', c a * v a' + (if a = a'.succ then m a' else 0) * μ ∈ S ⊔ V) :
    μ ^ 2 ^ b * (c 0 * ∏ a, m a) ∈ S * S ^ n ⊔ U * V ^ n := by
  choose known known_mem E E_mem split using fun a a' => Submodule.mem_sup.1 (entries a a')
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ b = k + 1 := ⟨2 ^ b - 1, by omega⟩
  have last : 2 ^ b + k = n := by omega
  have key := coeff_comp_X_add_C hk ((natDegree_det_bordered c m E).trans last.ge) μ
  rw [← det_bordered_add c m E v, last, coeff_det_bordered] at key
  rw [← sub_eq_of_eq_add' key]
  refine Submodule.sub_mem_sup (coeff_det_bordered_mem (fun a => (hc a).1) (fun a => (hm a).1) (fun a a' => ?_) k)
    (coeff_det_bordered_mem (fun a => (hc a).2) (fun a => (hm a).2) E_mem k)
  rw [← split, add_left_comm, ZModModule.add_self, add_zero]
  exact known_mem a a'

end SumsOfProducts.Referee
