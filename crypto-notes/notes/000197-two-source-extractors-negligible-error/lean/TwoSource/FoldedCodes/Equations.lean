import TwoSource.FoldedCodes.Symbols
import Shared.Algebra.Fields.Basic

/-!
# Multilinear equations between the dilates of a polynomial

These are the two halves of the argument of Guruswami and Rudra. Some nonzero multilinear `Q` vanishes on any given
small set, and few polynomials `f` solve `Q(f(Z), f(γ Z), …, f(γˢ⁻¹ Z)) = 0`.
-/

noncomputable section

namespace TwoSource

open Polynomial hiding funext
open Finset

variable {F R R' : Type} [Field F] [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R'] {s : ℕ}

/-- The value of the multilinear polynomial whose coefficient for the exponents `e` is `Q e`. -/
def multilinear (Q : (Fin s → Fin 2) → F) (y : Fin s → R) : R := ∑ e, algebraMap F R (Q e) * ∏ i, y i ^ (e i).val

theorem map_multilinear (φ : R →ₐ[F] R') (Q : (Fin s → Fin 2) → F) (y : Fin s → R) :
    φ (multilinear Q y) = multilinear Q fun i => φ (y i) := by
  simp only [multilinear, map_sum, map_mul, map_prod, map_pow, AlgHom.commutes]

theorem eval_multilinear (x : F) (Q : (Fin s → Fin 2) → F) (y : Fin s → F[X]) :
    (multilinear Q y).eval x = multilinear Q fun i => (y i).eval x := map_multilinear (aeval x) Q y

theorem natDegree_multilinear_le (Q : (Fin s → Fin 2) → F) {y : Fin s → F[X]} {d : Fin s → ℕ}
    (h : ∀ i, (y i).natDegree ≤ d i) : (multilinear Q y).natDegree ≤ ∑ i, d i :=
  natDegree_sum_le_of_forall_le _ _ fun e _ => (natDegree_C_mul_le _ _).trans <| (natDegree_prod_le _ _).trans <|
    sum_le_sum fun i _ =>
      natDegree_pow_le.trans ((Nat.mul_le_mul (Nat.le_of_lt_succ (e i).2) (h i)).trans (one_mul _).le)

/-- Substituting `Y ^ q ^ i` for the variables sends distinct monomials to distinct powers below `q ^ s`. -/
theorem multilinear_powers {q : ℕ} (hq : 2 ≤ q) {Q : (Fin s → Fin 2) → F} (ne : Q ≠ 0) :
    multilinear Q (fun i => (X : F[X]) ^ q ^ i.val) ≠ 0 ∧
      (multilinear Q fun i => (X : F[X]) ^ q ^ i.val).natDegree < q ^ s := by
  -- The exponents of a monomial become the digits of a number in base `q`.
  let number (e : Fin s → Fin 2) : Fin (q ^ s) := finFunctionFinEquiv (Fin.castLE hq ∘ e)
  have distinct : number.Injective := finFunctionFinEquiv.injective.comp (Fin.castLE_injective hq).comp_left
  have expand : multilinear Q (fun i => (X : F[X]) ^ q ^ i.val) = ∑ e, C (Q e) * X ^ (number e).val := by
    simp only [multilinear, ← pow_mul', prod_pow_eq_pow_sum]
    rfl
  rw [expand]
  refine ⟨fun zero => ne (funext fun e => ?_), ?_⟩
  · simpa [Fin.val_inj, distinct.eq_iff] using congrArg (coeff · (number e)) zero
  · exact (natDegree_sum_le_of_forall_le _ _ fun e _ => (natDegree_C_mul_X_pow_le _ _).trans
      (Nat.le_sub_one_of_lt (number e).2)).trans_lt (Nat.sub_lt (Nat.pow_pos (by omega)) one_pos)

variable [Fintype F]

/-- Interpolation: a nonzero multilinear polynomial vanishes at any fewer than `2 ^ s` points. -/
theorem exists_multilinear {ι : Type} [Fintype ι] (point : ι → Fin s → F) (few : Fintype.card ι < 2 ^ s) :
    ∃ Q : (Fin s → Fin 2) → F, Q ≠ 0 ∧ ∀ j, multilinear Q (point j) = 0 := by
  classical
  obtain ⟨Q, Q', ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun (Q : (Fin s → Fin 2) → F) j => multilinear Q (point j))
    (by simpa using Nat.pow_lt_pow_right (Fintype.one_lt_card (α := F)) few)
  refine ⟨Q - Q', sub_ne_zero.2 ne, fun j => Eq.trans ?_ (sub_eq_zero.2 (congrFun same j))⟩
  simp only [multilinear, Pi.sub_apply, map_sub, sub_mul, sum_sub_distrib]

/-- In the algebraic closure there is a `β ≠ 0` on which the Frobenius map is multiplication by `γ`. -/
theorem exists_frobenius_eigenvector {γ : F} (ne : γ ≠ 0) :
    ∃ β : AlgebraicClosure F, β ≠ 0 ∧ ∀ i : ℕ, β ^ Fintype.card F ^ i = algebraMap F _ (γ ^ i) * β := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card F = n + 1 + 1 := Nat.exists_eq_add_of_le' (Fintype.one_lt_card (α := F))
  obtain ⟨β, root⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) γ) n.add_one_pos
  refine ⟨β, fun zero => ne ((algebraMap F (AlgebraicClosure F)).injective ?_), fun i => ?_⟩
  · rw [← root, zero, map_zero, zero_pow n.succ_ne_zero]
  · induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, pow_mul, ih, mul_pow, ← map_pow, FiniteField.pow_card, hn, pow_succ β, root, pow_succ, map_mul,
        mul_assoc]

/-- Few messages solve a multilinear equation between their dilates. The value `f(β)` determines `f`, and it is a root
of `Q(Y, Y ^ q, …, Y ^ q ^ (s - 1))`. -/
theorem few_solutions [DecidableEq F] {γ : F} (hγ : IsPrimitiveRoot γ (Fintype.card F - 1)) {K : ℕ}
    (hK : K < Fintype.card F) {Q : (Fin s → Fin 2) → F} (ne : Q ≠ 0) (S : Finset (List F))
    (h : ∀ f ∈ S, f.length = K ∧ multilinear Q (fun i => (toPoly f).comp (C (γ ^ i.val) * X)) = 0) :
    #S < Fintype.card F ^ s := by
  classical
  have two := Fintype.one_lt_card (α := F)
  let L := AlgebraicClosure F
  obtain ⟨β, β_ne, frobenius⟩ := exists_frobenius_eigenvector (hγ.ne_zero (by omega))
  have roots {p : F[X]} (ne : p ≠ 0) {ι : Type} (A : Finset ι) (x : ι → L) (inj : Set.InjOn x A)
      (zero : ∀ a ∈ A, aeval (x a) p = 0) : #A ≤ p.natDegree := by
    rw [← card_image_of_injOn inj, ← natDegree_map (algebraMap F L)]
    exact card_le_natDegree_of_eval_eq_zero (Polynomial.map_ne_zero ne)
      (forall_mem_image.2 fun a ha => by rw [eval_map, ← aeval_def, zero a ha])
  obtain ⟨nonzero, degree⟩ := multilinear_powers two ne
  refine (roots nonzero S (fun f => aeval β (toPoly f)) (fun f hf f' hf' same => ?_) fun f hf => ?_).trans_lt degree
  · -- A difference that vanishes at `β` vanishes at its `q - 1` conjugates.
    by_contra differ
    obtain ⟨nonzero, degree⟩ := toPoly_sub (h f hf).1 (h f' hf').1 differ
    have := roots nonzero (range (Fintype.card F - 1)) (β ^ Fintype.card F ^ ·)
      (fun i hi j hj e => hγ.pow_inj (mem_range.1 hi) (mem_range.1 hj)
        ((algebraMap F L).injective (mul_right_cancel₀ β_ne (by simpa only [frobenius] using e))))
      fun i _ => by rw [FiniteField.aeval_pow_card_pow, map_sub, sub_eq_zero.2 same, zero_pow (by positivity)]
    rw [card_range] at this
    omega
  · have := congrArg (aeval β) (h f hf).2
    simpa only [map_multilinear, aeval_comp, map_mul, aeval_C, aeval_X, ← frobenius, FiniteField.aeval_pow_card_pow,
      map_zero, aeval_X_pow] using this

end TwoSource
