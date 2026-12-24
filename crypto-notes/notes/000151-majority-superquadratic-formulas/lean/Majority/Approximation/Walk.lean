import Majority.Approximation.Readers
import Shared.LinearAlgebra.OperatorNorm

/-!
# From two reflections to a polynomial

Steps 5 and 7 of the proof of Theorem 3.2. We are given the projection Π(z) that reads the input, a fixed reflection
R = 2Λ - I, and a unit vector e that Π(z) keeps. Let U = (2Π - I) R. The polynomial is the squared length of the mean of
e, U e, ..., U^(t-1) e. This is the paper's polynomial in ΠΛΠ, written so that no spectral theory is needed.

* If U fixes a vector close to e, then the mean is long (`accepts`).
* If 2e is a difference U w - w, then the sum telescopes and the mean is short (`rejects`).
* The vectors Π Uᵏ e obey the recurrence of the Chebyshev polynomials. If |R| has norm at most 9, then their weight
  grows by a factor of at most 19 with each step (`hasPolynomial_value`).
-/

namespace Majority.Approximation
open Finset Matrix

variable {ι V : Type} [Fintype V]

/-! ## Vectors of polynomials -/

/-- The entries of `v` are polynomials of degree at most `d`, and the vector of their weights has length at most `B`. -/
def HasPolynomials (d : ℕ) (B : ℝ) (v : (ι → Bool) → V → ℝ) : Prop :=
  ∃ w : V → ℝ, l2Norm w ≤ B ∧ ∀ i, HasPolynomial d (w i) fun z => v z i

namespace HasPolynomials
variable {d d' : ℕ} {B B' : ℝ} {u v : (ι → Bool) → V → ℝ}

theorem mono (h : HasPolynomials d B v) (hd : d ≤ d') (hB : B ≤ B') : HasPolynomials d' B' v :=
  h.imp fun _ hw => ⟨hw.1.trans hB, fun i => (hw.2 i).mono hd le_rfl⟩

theorem const (e : V → ℝ) : HasPolynomials d (l2Norm e) fun _ : ι → Bool => e :=
  ⟨_, (l2Norm_norm e).le, fun i => .const (e i)⟩

/-- Reading the input costs one degree and no weight. -/
theorem read (h : HasPolynomials d B v) (P : Reader ι V) : HasPolynomials (1 + d) B fun z => P.proj z *ᵥ v z :=
  let ⟨w, hB, hw⟩ := h
  ⟨P.proj (fun _ => true) *ᵥ w, ((P.isProjection _).l2Norm_mulVec_le w).trans hB,
    fun i => .sum fun j _ => (P.entry i j).mul (hw j)⟩

/-- A fixed matrix `R` multiplies the weight by at most the norm of |R|. -/
theorem mulVec (h : HasPolynomials d B v) {R : Matrix V V ℝ} {c : ℝ} (hR : (R.map abs).opNorm ≤ c) :
    HasPolynomials d (c * B) fun z => R *ᵥ v z :=
  let ⟨w, hB, hw⟩ := h
  ⟨R.map abs *ᵥ w, (l2Norm_mulVec_le_of_opNorm_le hR w).trans (mul_le_mul_of_nonneg_left hB ((opNorm_nonneg _).trans hR)),
    fun i => .sum fun j _ => (hw j).const_mul (R i j)⟩

theorem two_mul_sub (hu : HasPolynomials d B u) (hv : HasPolynomials d B' v) :
    HasPolynomials d (2 * B + B') fun z => (2 : ℝ) • u z - v z := by
  obtain ⟨w, hB, hw⟩ := hu
  obtain ⟨w', hB', hw'⟩ := hv
  refine ⟨(2 : ℝ) • w + w', (l2Norm_add_le _ _).trans ?_,
    fun i => by simpa [sub_eq_add_neg] using ((hw i).const_mul 2).add ((hw' i).const_mul (-1))⟩
  rw [l2Norm_smul, Real.norm_two]
  gcongr

theorem dot (h : HasPolynomials d B v) {e : V → ℝ} (he : l2Norm e = 1) : HasPolynomial d B fun z => e ⬝ᵥ v z := by
  obtain ⟨w, small, hw⟩ := h
  have cauchy := dotProduct_le_l2Norm_mul (fun i => ‖e i‖) w
  rw [l2Norm_norm, he, one_mul] at cauchy
  exact (HasPolynomial.sum fun i _ => (hw i).const_mul (e i)).mono le_rfl (cauchy.trans small)

end HasPolynomials

/-! ## The walk -/

/-- A projection that reads the input, a reflection `R` such that |R| has norm at most 9, and a starting vector. -/
structure Walk (ι V : Type) [Fintype V] extends Reader ι V where
  R : Matrix V V ℝ
  R_symm : R.IsSymm
  R_R : ∀ x, R *ᵥ R *ᵥ x = x
  abs_le : (R.map abs).opNorm ≤ 9
  start : V → ℝ
  start_unit : start ⬝ᵥ start = 1
  proj_start : ∀ z, proj z *ᵥ start = start

private theorem dot_mulVec_comm {M : Matrix V V ℝ} (symm : M.IsSymm) (x y : V → ℝ) : x ⬝ᵥ M *ᵥ y = M *ᵥ x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, symm.eq]

namespace Walk
variable (U : Walk ι V) (z : ι → Bool)

/-- The rotation U = (2Π - I) R. -/
def step (x : V → ℝ) : V → ℝ := (2 : ℝ) • U.proj z *ᵥ U.R *ᵥ x - U.R *ᵥ x

/-- Uᵏ e. -/
def state (k : ℕ) : V → ℝ := (U.step z)^[k] U.start

/-- e + U e + ... + U^(t-1) e. -/
def total (t : ℕ) : V → ℝ := ∑ k ∈ range t, U.state z k

/-- The squared length of the mean of the first `t` states. -/
noncomputable def value (t : ℕ) : ℝ := (U.total z t ⬝ᵥ U.total z t) / t ^ 2

theorem state_succ (k : ℕ) : U.state z (k + 1) = U.step z (U.state z k) := Function.iterate_succ_apply' ..

theorem step_dot_step (x y : V → ℝ) : U.step z x ⬝ᵥ U.step z y = x ⬝ᵥ y := by
  simp only [step, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    dot_mulVec_comm (U.isSymm z) (U.proj z *ᵥ _), dot_mulVec_comm (U.isSymm z) (U.R *ᵥ x), U.idem,
    dot_mulVec_comm U.R_symm (U.R *ᵥ x), U.R_R]
  ring

theorem iterate_dot_iterate (k : ℕ) (x y : V → ℝ) : (U.step z)^[k] x ⬝ᵥ (U.step z)^[k] y = x ⬝ᵥ y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step_dot_step, ih]

theorem value_eq (t : ℕ) : U.value z t = (∑ k ∈ range t, ∑ l ∈ range t, U.state z k ⬝ᵥ U.state z l) / t ^ 2 := by
  rw [value, total, sum_dotProduct]; simp only [dotProduct_sum]

theorem value_nonneg (t : ℕ) : 0 ≤ U.value z t := div_nonneg (dotProduct_self_star_nonneg _) (sq_nonneg _)

theorem value_le_one (t : ℕ) : U.value z t ≤ 1 := by
  have unit (k : ℕ) : l2Norm (U.state z k) = 1 :=
    l2Norm_eq_one_iff.2 ((U.iterate_dot_iterate z k U.start U.start).trans U.start_unit)
  have le (k l : ℕ) : U.state z k ⬝ᵥ U.state z l ≤ 1 := (dotProduct_le_l2Norm_mul _ _).trans (by rw [unit, unit, one_mul])
  rw [value_eq]
  exact div_le_one_of_le₀ ((sum_le_sum fun k _ => sum_le_sum fun l _ => le k l).trans (by simp [sq])) (sq_nonneg _)

/-! ## Witnesses decide the value -/

/-- A short vector that both reflections fix, and that has a component 1 along e, keeps the value large. -/
theorem accepts {u : V → ℝ} (hR : U.R *ᵥ u = u) (hP : U.proj z *ᵥ u = u) (he : U.start ⬝ᵥ u = 1) {t : ℕ} (ht : 0 < t) :
    1 ≤ U.value z t * (u ⬝ᵥ u) := by
  have fixed : U.step z u = u := by rw [step, hR, hP, two_smul, add_sub_cancel_right]
  have each (k : ℕ) : U.state z k ⬝ᵥ u = 1 := by
    rw [← he, ← U.iterate_dot_iterate z k U.start u, Function.iterate_fixed fixed, state]
  have all : U.total z t ⬝ᵥ u = t := by simp [total, sum_dotProduct, each]
  rw [value, div_mul_eq_mul_div, one_le_div (by positivity), ← all]
  simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ (U.total z t) u

/-- A short vector that `R` negates, and that is projected to -e, keeps the value small. -/
theorem rejects {w : V → ℝ} (hR : U.R *ᵥ w = -w) (hP : U.proj z *ᵥ w = -U.start) (t : ℕ) :
    U.value z t ≤ (w ⬝ᵥ w) / t ^ 2 := by
  have linear (x y : V → ℝ) : U.step z (x - y) = U.step z x - U.step z y := by
    simp only [step, mulVec_sub, smul_sub]; abel
  have each (k : ℕ) : (U.step z)^[k + 1] w - (U.step z)^[k] w - U.state z k = U.state z k := by
    induction k with
    | zero =>
      simp only [state, zero_add, Function.iterate_one, Function.iterate_zero, id, step, hR, mulVec_neg, hP, two_smul]
      abel
    | succ k ih => simpa only [linear, state_succ, Function.iterate_succ_apply'] using congrArg (U.step z) ih
  have telescope : (U.step z)^[t] w - w = U.total z t + U.total z t := by
    rw [total, ← sum_add_distrib]
    exact (sum_range_sub (fun k => (U.step z)^[k] w) t).symm.trans (sum_congr rfl fun k _ => eq_add_of_sub_eq (each k))
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have minus := congrArg₂ dotProduct telescope telescope
  have plus := dotProduct_self_star_nonneg ((U.step z)^[t] w + w)
  simp only [star_trivial, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, iterate_dot_iterate] at plus minus
  linarith

/-! ## The degree and the weight -/

theorem proj_step (x : V → ℝ) : U.proj z *ᵥ U.step z x = U.proj z *ᵥ U.R *ᵥ x := by
  rw [step, mulVec_sub, mulVec_smul, U.idem, two_smul, add_sub_cancel_right]

/-- The recurrence of the Chebyshev polynomials. -/
theorem proj_state_add_two (k : ℕ) : U.proj z *ᵥ U.state z (k + 2) =
    (2 : ℝ) • U.proj z *ᵥ U.R *ᵥ U.proj z *ᵥ U.state z (k + 1) - U.proj z *ᵥ U.state z k := by
  rw [state_succ, state_succ, proj_step, proj_step, step, mulVec_sub, mulVec_sub, U.R_R, mulVec_smul, mulVec_smul]

theorem hasPolynomials_state : ∀ k, HasPolynomials k (19 ^ k) fun z => U.proj z *ᵥ U.state z k
  | 0 => by
    simp only [state, Function.iterate_zero, id, U.proj_start]
    exact (HasPolynomials.const U.start).mono le_rfl (l2Norm_eq_one_iff.2 U.start_unit).le
  | 1 => by
    have h := (((hasPolynomials_state 0).mulVec U.abs_le).read U.toReader).mono le_rfl (show _ ≤ (19 : ℝ) ^ 1 by norm_num)
    simpa only [state, Function.iterate_zero, id, U.proj_start, Function.iterate_one, proj_step] using h
  | k + 2 => by
    simp only [proj_state_add_two]
    have last := ((hasPolynomials_state (k + 1)).mulVec U.abs_le).read U.toReader
    refine (last.two_mul_sub ((hasPolynomials_state k).mono (by omega) le_rfl)).mono (by omega) ?_
    simp only [pow_add]
    linarith [show (0 : ℝ) ≤ 19 ^ k by positivity]

/-- With d + 1 states, the value is a polynomial of degree at most d and weight at most 19^d. -/
theorem hasPolynomial_value (d : ℕ) : HasPolynomial d (19 ^ d) fun z => U.value z (d + 1) := by
  have ordered (k l : ℕ) (hkl : k ≤ l) (hl : l ∈ range (d + 1)) :
      HasPolynomial d (19 ^ d) fun z => U.state z k ⬝ᵥ U.state z l := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkl
    have hj : j ≤ d := by have := mem_range.1 hl; omega
    have shift (z : ι → Bool) : U.state z k ⬝ᵥ U.state z (k + j) = U.start ⬝ᵥ U.proj z *ᵥ U.state z j := by
      rw [dot_mulVec_comm (U.isSymm z), U.proj_start, state, state, Function.iterate_add_apply, iterate_dot_iterate, state]
    simp only [shift]
    exact ((U.hasPolynomials_state j).dot (l2Norm_eq_one_iff.2 U.start_unit)).mono hj (pow_le_pow_right₀ (by norm_num) hj)
  have all := (HasPolynomial.sum fun k hk => HasPolynomial.sum (f := fun l z => U.state z k ⬝ᵥ U.state z l) fun l hl =>
    (le_total k l).elim (ordered k l · hl) fun h => by simpa only [dotProduct_comm] using ordered l k h hk).const_mul
    (((d + 1 : ℕ) : ℝ) ^ 2)⁻¹
  simp only [value_eq, div_eq_inv_mul]
  refine all.mono le_rfl (le_of_eq ?_)
  rw [abs_of_nonneg (by positivity)]
  simp only [sum_const, card_range, nsmul_eq_mul]
  field_simp

end Walk
end Majority.Approximation
