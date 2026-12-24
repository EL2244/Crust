import Shared.Algebra.MvPolynomial.Functions
import Shared.Algebra.Polynomial.Taylor

/-!
# Taylor expansion at the generic point

The field `K` will be `F(X)`, with its derivative `d` and the point `x = X`. A rational function then has two guises: it
is an element `φ` of `K`, and it is a quotient `g / q` of polynomials over `K` with constant coefficients. This file
links them: the Taylor polynomial of `g / q` at `x` has the coefficients `d^[j] φ / j!`. All orders are below the
characteristic, so ordinary derivatives can replace the paper's Hasse derivatives of rational functions.
-/

noncomputable section

namespace ShamirLeakage.ListRecovery

open Finset Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K] {n : ℕ}

/-- The polynomial of degree less than `n` whose derivatives at `x` are `Y 0, …, Y (n - 1)`. -/
def taylorPoly (x : K) (Y : Fin n → K) : K[X] := ∑ j, Y j • (C (j.val.factorial : K)⁻¹ * (X - C x) ^ j.val)

theorem taylorPoly_const_mul (x c : K) (Y : Fin n → K) : taylorPoly x (fun j => c * Y j) = C c * taylorPoly x Y := by
  rw [← smul_eq_C_mul, taylorPoly, taylorPoly, Finset.smul_sum]
  simp only [mul_smul]

theorem hasDegreeLEIn_taylorPoly {Ω σ : Type} {v : Ω → σ → K} {Y : Ω → Fin n → K} {s : ℕ} (x : K) (l : K[X] →ₗ[K] K)
    (low : ∀ j, HasDegreeLEIn v (Y · j) s) : HasDegreeLEIn v (fun ω => l (taylorPoly x (Y ω))) s := by
  simp only [taylorPoly, map_sum, map_smul, smul_eq_mul]
  exact .sum fun j _ => (low j).mul_const _

/-- Taylor's formula for a polynomial. -/
theorem pow_dvd_sub_taylorPoly (char : IsUnit (n.factorial : K)) {x : K} {Y : Fin n → K} {f : K[X]} :
    (X - C x) ^ n ∣ f - taylorPoly x Y ↔ ∀ j : Fin n, (derivative^[j] f).eval x = Y j := by
  rw [X_sub_C_pow_dvd_iff_hasseDeriv, ← Fin.forall_iff (p := fun j : Fin n => (hasseDeriv j _).eval x = 0)]
  refine forall_congr' fun j => ?_
  have value : (hasseDeriv j (taylorPoly x Y)).eval x = Y j / j.val.factorial := by
    rw [← taylor_coeff, taylorPoly, map_sum, finsetSum_coeff]
    simp [taylor_mul, taylor_pow, coeff_X_pow, Fin.val_inj, div_eq_mul_inv]
  rw [map_sub, eval_sub, sub_eq_zero, value, eq_div_iff (char.natCast_factorial_of_le j.2.le).ne_zero,
    iterate_derivative_eq_factorial_smul]
  simp [mul_comm]

/-- The first `n` derivatives of the polynomial `f` at `x` are those of the field element `φ`. -/
def Osculates (d : Derivation F K K) (x : K) (n : ℕ) (f : K[X]) (φ : K) : Prop :=
  ∀ j < n, (derivative^[j] f).eval x = d^[j] φ

variable {d : Derivation F K K} {x φ ψ : K} {f g q : K[X]}

theorem Osculates.mul (hf : Osculates d x n f φ) (hg : Osculates d x n g ψ) : Osculates d x n (f * g) (φ * ψ) := by
  induction n generalizing f g φ ψ with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    rintro (- | j) hj
    · exact eval_mul.trans (congrArg₂ (· * ·) (hf 0 hj) (hg 0 hj))
    · have left := ih (f := derivative f) (φ := d φ) (fun j hj => hf (j + 1) (by omega)) fun j hj => hg j (by omega)
      have right := ih (g := derivative g) (ψ := d ψ) (fun j hj => hf j (by omega)) fun j hj => hg (j + 1) (by omega)
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_mul, d.leibniz, iterate_map_add,
        iterate_map_add, eval_add, left j (by omega), right j (by omega), add_comm, mul_comm (d φ)]
      rfl

/-- The field element `φ` is the rational function `g / q`, in lowest terms and with degrees at most `a` and `b`. -/
structure IsFraction (d : Derivation F K K) (x : K) (a b : ℕ) (φ : K) (g q : K[X]) : Prop where
  coprime : IsCoprime g q
  num_le : g.natDegree ≤ a
  den_le : q.natDegree ≤ b
  regular : q.eval x ≠ 0
  value : g.eval x = φ * q.eval x
  num_osculates : ∀ n, Osculates d x n g (g.eval x)
  den_osculates : ∀ n, Osculates d x n q (q.eval x)

/-- Taylor's formula for a rational function. -/
theorem IsFraction.pow_dvd {a b : ℕ} (h : IsFraction d x a b φ g q) (char : IsUnit (n.factorial : K)) :
    (X - C x) ^ n ∣ g - taylorPoly x (fun j : Fin n => d^[j] φ) * q := by
  have series : Osculates d x n (taylorPoly x fun j : Fin n => d^[j] φ) φ := fun j hj =>
    (pow_dvd_sub_taylorPoly char (Y := fun j : Fin n => d^[j] φ)).1 (by rw [sub_self]; exact dvd_zero _) ⟨j, hj⟩
  have product := (pow_dvd_sub_taylorPoly char).2 fun j => series.mul (h.den_osculates n) j j.2
  have numerator := (pow_dvd_sub_taylorPoly char).2 fun j => h.num_osculates n j j.2
  rw [h.value] at numerator
  simpa only [sub_sub_sub_cancel_right] using dvd_sub numerator product

end ShamirLeakage.ListRecovery
