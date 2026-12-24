import AndGates.Circuits.Counting
import Shared.Algebra.Polynomial.Lagrange

/-!
# The cost of arithmetic in a field

A product in the field with `2 ^ m` elements takes `m²` AND gates, while multiplication by a constant is free. So a
polynomial of degree less than `u²` can be evaluated with about `2 u` products, by the method of Paterson and Stockmeyer.
-/

namespace AndGates.Tight

open Finset Polynomial

variable {X Y : Type} [AddCommGroup X] [Module 𝔽₂ X] [AddCommGroup Y] [Module 𝔽₂ Y] {m : ℕ} (K : BinaryField m)

/-- Schoolbook multiplication. -/
theorem hasAnds_mul : HasAnds (fun p : K × K => p.1 * p.2) (m ^ 2) := by
  let b := Module.Basis.ofEquivFun K.ofBits.symm
  have bits (i j) : HasAnds (fun p : K × K => b.repr p.1 i * b.repr p.2 j) 1 :=
    (HasAnds.linear (b.coord i ∘ₗ .fst 𝔽₂ K K)).mul (.linear (b.coord j ∘ₗ .snd 𝔽₂ K K))
  refine ((HasAnds.sum univ fun i _ => .sum univ fun j _ => (bits i j).map (.toSpanSingleton 𝔽₂ K (b i * b j))).congr
    fun p => ?_).mono (by simp [sq])
  conv_rhs => rw [← b.sum_repr p.1, ← b.sum_repr p.2, sum_mul_sum]
  simp only [LinearMap.toSpanSingleton_apply, smul_mul_smul_comm]

/-- Any linear function of `a, a x, …, a x^(p-1)` takes `p` products. -/
private theorem hasAnds_progression {p : ℕ} (φ : Fin p → K →ₗ[𝔽₂] Y) :
    HasAnds (fun (a, x) => ∑ i, φ i (a * x ^ i.val) : K × K → Y) (p * m ^ 2) := by
  induction p with
  | zero => simpa using HasAnds.const (X := K × K) (0 : Y)
  | succ p ih =>
    have rest := (ih (φ ·.succ)).comp ((hasAnds_mul K).pair (.linear (.snd 𝔽₂ K K)))
    refine (((HasAnds.linear (φ 0 ∘ₗ .fst 𝔽₂ K K)).add rest).congr fun _ => ?_).mono (le_of_eq (by ring))
    simp [Fin.sum_univ_succ, pow_succ', mul_assoc]

theorem hasAnds_powers (p : ℕ) : HasAnds (fun (x : K) (i : Fin p) => x ^ i.val) (p * m ^ 2) := by
  simpa [univ_sum_single] using
    (hasAnds_progression K (LinearMap.single 𝔽₂ fun _ : Fin p => K)).comp ((HasAnds.const 1).pair (.linear .id))

/-- Horner's rule, when the coefficients and the point are free. -/
theorem hasAnds_horner {p : ℕ} (c : Fin p → X →ₗ[𝔽₂] K) (t : X →ₗ[𝔽₂] K) :
    HasAnds (fun x => ∑ i, c i x * t x ^ i.val) (p * m ^ 2) := by
  induction p with
  | zero => simpa using HasAnds.const (X := X) (0 : K)
  | succ p ih =>
    have rest := (hasAnds_mul K).comp ((ih (c ·.succ)).pair (.linear t))
    refine (((HasAnds.linear (c 0)).add rest).congr fun _ => ?_).mono (le_of_eq (by ring))
    simp [Fin.sum_univ_succ, pow_succ, sum_mul, mul_assoc]

/-- **Paterson and Stockmeyer.** Once `1, x, …, x^u` are known, polynomials of degree less than `u` are free. They are the
coefficients of `P` as a polynomial in `x^u`, to which Horner's rule applies. -/
theorem hasAnds_eval {u : ℕ} {P : Polynomial K} (degree : P ∈ degreeLT K (u * u)) :
    HasAnds (fun x => P.eval x) ((2 * u + 1) * m ^ 2) := by
  let piece (i : Fin u) : (Fin (u + 1) → K) →ₗ[𝔽₂] K :=
    ∑ j : Fin u, LinearMap.mulLeft 𝔽₂ (P.coeff (j + u * i)) ∘ₗ .proj j.castSucc
  refine (((hasAnds_horner K piece (.proj (.last u))).comp (hasAnds_powers K (u + 1))).congr fun x => ?_).mono
    (le_of_eq (by ring))
  rw [eval_eq_sum_of_mem_degreeLT degree, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [piece, sum_mul, pow_add, pow_mul, mul_assoc]

end AndGates.Tight
