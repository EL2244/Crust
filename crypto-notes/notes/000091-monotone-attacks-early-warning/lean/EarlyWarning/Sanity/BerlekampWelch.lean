import EarlyWarning.Programs.Elimination
import Shared.Algebra.Polynomial.Roots

/-!
# The Berlekamp–Welch algorithm, with erasures

The received word is `y`, and `w` is zero at the erased entries. Given the number `e` of errors, one linear system finds a monic polynomial
`E` of degree `e` that vanishes at the errors, and a second one finds the message from the entries at which `E` does not vanish.
-/

noncomputable section
namespace EarlyWarning.BerlekampWelch
open Matrix Polynomial

variable {ι κ F : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] [Field F] [DecidableEq F]

/-- Solve `A x = b`, leaving out the equations at which `w` is zero. -/
def solveMasked (w : ι → F) (A : Matrix ι κ F) (b : ι → F) : κ → F := solveLinear (of fun i j => w i * A i j) fun i => w i * b i

theorem solveMasked_spec {w : ι → F} {A : Matrix ι κ F} {b : ι → F} (x : κ → F) (h : ∀ i, w i ≠ 0 → (A *ᵥ x) i = b i) :
    ∀ i, w i ≠ 0 → (A *ᵥ solveMasked w A b) i = b i := by
  have masked (x) : (of (fun i j => w i * A i j) *ᵥ x = fun i => w i * b i) ↔ ∀ i, w i ≠ 0 → (A *ᵥ x) i = b i :=
    funext_iff.trans (forall_congr' fun i => by
      rw [show (of (fun i j => w i * A i j) *ᵥ x) i = w i * (A *ᵥ x) i from smul_dotProduct (w i) (A i) x, mul_eq_mul_left_iff]
      tauto)
  exact (masked _).1 (mulVec_solveLinear ⟨x, (masked x).2 h⟩)

variable (point : ι → F) (K e : ℕ) (w y : ι → F)

/-- The matrix that evaluates a polynomial with `n` coefficients. -/
def powers (n : ℕ) : Matrix ι (Fin n) F := rectVandermonde point 1 n

/-- The equations `N(x) = y E(x)`, for the lower coefficients of `E` and the coefficients of `N`. -/
def keyEquations : Matrix ι (Fin e ⊕ Fin (e + K)) F := fromCols (of fun i d => y i * -powers point e i d) (powers point (e + K))

/-- The values of `E`. -/
def locator : ι → F :=
  (fun i => point i ^ e) + powers point e *ᵥ (solveMasked w (keyEquations point K e y) (fun i => y i * point i ^ e) ∘ .inl)

/-- The result of the algorithm. -/
def message : Fin K → F := solveMasked (fun i => w i * locator point K e w y i) (powers point K) y

/-! ## Correctness -/

theorem exists_coefficients {n : ℕ} {p : F[X]} (h : p.degree < n) : ∃ c : Fin n → F, ofFn n c = p := by
  rcases eq_or_ne p 0 with rfl | ne
  exacts [⟨0, ofFn_zero n⟩, ⟨_, ofFn_comp_toFn_eq_id_of_natDegree_lt ((natDegree_lt_iff_degree_lt ne).2 h)⟩]

omit [Fintype ι] in
theorem powers_mulVec {n : ℕ} (c : Fin n → F) (i : ι) : (powers point n *ᵥ c) i = (ofFn n c).eval (point i) := by
  simp [powers, mulVec, dotProduct, rectVandermonde_apply, ofFn_eq_sum_monomial, eval_finsetSum, mul_comm]

omit [Fintype ι] in
theorem keyEquations_iff (x : Fin e ⊕ Fin (e + K) → F) (i : ι) : (keyEquations point K e y *ᵥ x) i = y i * point i ^ e ↔
    (ofFn (e + K) (x ∘ .inr)).eval (point i) = (X ^ e + ofFn e (x ∘ .inl)).eval (point i) * y i := by
  have : (of (fun i d => y i * -powers point e i d) *ᵥ (x ∘ .inl)) i = y i * -(powers point e *ᵥ (x ∘ .inl)) i :=
    (smul_dotProduct (y i) (-powers point e i) _).trans (congrArg (y i * ·) (neg_dotProduct _ _))
  rw [keyEquations, fromCols_mulVec, Pi.add_apply, this, powers_mulVec, powers_mulVec, eval_add, eval_pow, eval_X]
  constructor <;> intro h <;> linear_combination h

variable {point K e w y} {P : Fin K → F} {kept wrong : Finset ι}

theorem degree_mul_ofFn {E : F[X]} (h : E.degree = e) : (E * ofFn K P).degree < (e + K : ℕ) := by
  rw [degree_mul, h, Nat.cast_add]
  exact WithBot.add_lt_add_left WithBot.coe_ne_bot (ofFn_degree_lt P)

variable (mem_kept : ∀ i, w i ≠ 0 ↔ i ∈ kept) (right : ∀ i ∈ kept, i ∉ wrong → (powers point K *ᵥ P) i = y i)
include mem_kept right

/-- The first system has a solution, in which `E` has its roots at the errors and `N = E P`. So the algorithm finds some solution. -/
theorem exists_locator : ∃ E N : F[X], E.degree = wrong.card ∧ N.degree < (wrong.card + K : ℕ) ∧
    (∀ i, locator point K wrong.card w y i = E.eval (point i)) ∧ ∀ i ∈ kept, N.eval (point i) = E.eval (point i) * y i := by
  have degree_nodal : (Lagrange.nodal wrong point).degree = wrong.card := Lagrange.degree_nodal
  obtain ⟨a, ha⟩ := exists_coefficients (n := wrong.card) (p := Lagrange.nodal wrong point - X ^ wrong.card)
    ((degree_sub_lt_left (by rw [degree_nodal, degree_X_pow]) Lagrange.nodal_ne_zero
      (Lagrange.nodal_monic.trans (monic_X_pow _).symm)).trans_eq degree_nodal)
  obtain ⟨b, hb⟩ := exists_coefficients (degree_mul_ofFn (P := P) degree_nodal)
  have solved := solveMasked_spec (w := w) (Sum.elim a b) fun i hi => (keyEquations_iff point K wrong.card y _ i).2 (by
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr, ha, hb, add_sub_cancel, eval_mul]
    by_cases h : i ∈ wrong
    · rw [Lagrange.eval_nodal_at_node h, zero_mul, zero_mul]
    · rw [← powers_mulVec, right i ((mem_kept i).1 hi) h])
  simp only [keyEquations_iff, mem_kept] at solved
  refine ⟨_, _, ?_, ofFn_degree_lt _, fun i => ?_, solved⟩
  · rw [degree_add_eq_left_of_degree_lt ((ofFn_degree_lt _).trans_eq (degree_X_pow _).symm), degree_X_pow]
  · rw [locator, Pi.add_apply, powers_mulVec, eval_add, eval_pow, eval_X]

/-- The algorithm finds `P`, if twice the number of errors plus `K` is at most the number of entries that are kept. -/
theorem message_eq (distinct : Function.Injective point) (fits : 2 * wrong.card + K ≤ kept.card) :
    message point K wrong.card w y = P := by
  classical
  obtain ⟨E, N, degree_E, degree_N, values, solved⟩ := exists_locator mem_kept right
  have many {S : Finset ι} (few : S.card ≤ wrong.card) {n : ℕ} (le : n ≤ wrong.card + K) : (n : WithBot ℕ) ≤ (kept \ S).card :=
    Nat.cast_le.2 (le_trans (by omega) (Finset.le_card_sdiff S kept))
  -- Every solution has `N = E P`, since the two sides agree at the correct entries.
  have product : N = E * ofFn K P := eq_of_degrees_lt_of_eval_index_eq (kept \ wrong) distinct.injOn
    (degree_N.trans_le (many le_rfl le_rfl)) ((degree_mul_ofFn degree_E).trans_le (many le_rfl le_rfl)) fun i hi => by
      rw [Finset.mem_sdiff] at hi
      rw [solved i hi.1, eval_mul, ← powers_mulVec, right i hi.1 hi.2]
  -- So the entries at which `E` does not vanish are correct, and there are at least `K` of them.
  have correct (i) (h : w i * E.eval (point i) ≠ 0) : (powers point K *ᵥ P) i = y i := mul_left_cancel₀ (right_ne_zero_of_mul h)
    (by rw [powers_mulVec, ← eval_mul, ← product, solved i ((mem_kept i).1 (left_ne_zero_of_mul h))])
  have enough := many ((card_filter_eval_comp_eq_zero_le (ne_zero_of_coe_le_degree degree_E.ge) (s := kept) distinct.injOn).trans
    (natDegree_eq_of_degree_eq_some degree_E).le) (Nat.le_add_left K _)
  simp only [message, values]
  refine injective_ofFn K (eq_of_degrees_lt_of_eval_index_eq _ distinct.injOn
    ((ofFn_degree_lt _).trans_le enough) ((ofFn_degree_lt P).trans_le enough) fun i hi => ?_)
  rw [Finset.mem_sdiff, Finset.mem_filter] at hi
  have h := mul_ne_zero ((mem_kept i).2 hi.1) fun zero => hi.2 ⟨hi.1, zero⟩
  have same := (solveMasked_spec P correct i h).trans (correct i h).symm
  rwa [powers_mulVec, powers_mulVec] at same

end EarlyWarning.BerlekampWelch
