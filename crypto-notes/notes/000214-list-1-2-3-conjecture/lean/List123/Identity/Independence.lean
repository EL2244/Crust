import List123.Identity.BrionVergne
import List123.Identity.Parameters

/-!
# Linear independence (Section 5.3)

Each `M_u` is a free `T`-module, with the standard fractions as a basis. This is what allows us to compare two routes.
-/

noncomputable section

open Finset
open MvPolynomial hiding X C
open MvPolynomial renaming X → param, C → const

namespace List123

variable {K σ E : Type*} [Field K] [Fintype σ] [Fintype E] [Arrangement K σ E]

/-- At a monomial in `λ` of least degree, the operators `∇` act as plain derivatives. -/
theorem coeff_smul_of_lowest {R : ParamOp E σ K} {d : E →₀ ℕ} (hR : ∀ d' : E →₀ ℕ, ∑ e, d' e < ∑ e, d e → R.coeff d' = 0)
    (s : RatFun σ K) : (R • (const s : ParamFun E σ K)).coeff d = R.coeff d • s := by
  have monomial_smul (d : E →₀ ℕ) (g : ParamFun E σ K) : (monomial d 1 : ParamOp E σ K) • g = monomial d 1 * g := by
    induction d using exponent_induction generalizing g with
    | zero => simp
    | succ d e ih => simp only [monomial_add_single, pow_one, mul_smul, ih, param_smul, mul_assoc]
  have term (d' : E →₀ ℕ) (P : DiffOp σ K) : (monomial d' P • (const s : ParamFun E σ K)).coeff d =
      if d' ≤ d then ((const P : ParamOp E σ K) • (const s : ParamFun E σ K)).coeff (d - d') else 0 := by
    rw [← mul_one P, ← C_mul_monomial, mul_comm, mul_smul, monomial_smul, coeff_monomial_mul', one_mul, mul_one]
  conv_lhs => rw [R.as_sum]
  rw [sum_smul, coeff_sum, sum_eq_single d]
  · rw [term, ite_eq_left le_rfl, tsub_self, ← constantCoeff_eq, constantCoeff_smul, constantCoeff_C, constantCoeff_C]
  · refine fun d' hd' hne => (term d' _).trans (ite_eq_right fun h => mem_support_iff.1 hd' (hR d' ?_))
    obtain ⟨e, he⟩ : ∃ e, d' e ≠ d e := not_forall.1 fun h => hne (Finsupp.ext h)
    exact sum_lt_sum (fun e _ => h e) ⟨e, mem_univ e, Nat.lt_of_le_of_ne (h e) he⟩
  · exact fun h => by simp [notMem_support_iff.1 h]

variable [DecidableEq E]

/-- The element `f^u s_r` of `M`. -/
def standard (u : E → ℤ) (r : StandardBasis E) : ParamFun E σ K := const (frac u r.1)

theorem generated_eq_span (u : E → ℤ) : generated u = Submodule.span (ParamOp E σ K) (Set.range (standard u)) := by
  refine le_antisymm (generated_le fun B hB => ?_) (Submodule.span_le.2 fun _ ⟨r, hr⟩ => hr ▸ r.2.isBasis.frac_mem u)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hB.frac_mem_span u)
  rw [← hc, map_sum]
  exact sum_mem fun r _ => const_smul_mem fun _ => Submodule.subset_span ⟨r, rfl⟩

variable [CharZero K]

/-- For `u = 0`, a lowest monomial in `λ` of a relation would give a relation without parameters. -/
theorem linearIndependent_standard_zero : LinearIndependent (ParamOp E σ K) (standard (0 : E → ℤ)) := by
  refine Fintype.linearIndependent_iff.2 fun R hR r => eq_zero_iff.2 fun d => ?_
  revert r
  induction hn : ∑ e, d e using Nat.strong_induction_on generalizing d with | _ n ih
  refine Fintype.linearIndependent_iff.1 brion_vergne (fun r => (R r).coeff d) ?_
  have := congrArg (·.coeff d) hR
  rw [coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
  exact (sum_congr rfl fun r _ => (coeff_smul_of_lowest (fun d' hd' => ih _ (hd'.trans_eq hn) d' rfl r) _).symm).trans this

/-- Lemma 5.3 for the standard bases. The shift reduces every `u` to `u = 0`. -/
theorem linearIndependent_standard (u : E → ℤ) : LinearIndependent (ParamOp E σ K) (standard u) := by
  refine Fintype.linearIndependent_iff.2 fun R hR r => ?_
  have shifted : ∑ r, translate (-u) (R r) • standard (0 : E → ℤ) r = 0 := by
    have (r : StandardBasis E) : standard 0 r = shift (-u) (standard u r) := by
      rw [shift, standard, standard, translate_C, ← map_mul, power_mul_frac, add_neg_cancel]
    simp only [this, ← shift_smul]
    simp only [shift, ← mul_sum, ← map_sum, hR, map_zero, mul_zero]
  rw [← translate_translate_neg u (R r), Fintype.linearIndependent_iff.1 linearIndependent_standard_zero _ shifted r, map_zero]

/-- **Lemma 5.3,** for any choice of bases whose fractions `1 / f_B` are linearly independent over `K`. -/
theorem linearIndependent_frac {ι : Type*} [Fintype ι] {B : ι → Finset E} (hB : ∀ r, IsBasis (B r))
    (hK : LinearIndependent K fun r => frac 0 (B r)) (u : E → ℤ) :
    LinearIndependent (ParamOp E σ K) fun r => (const (frac u (B r)) : ParamFun E σ K) := by
  -- Write the fractions in terms of the standard ones. The coefficients lie in `K`.
  choose c hc using fun r => (Submodule.mem_span_range_iff_exists_fun K).1 ((hB r).frac_mem_span 0)
  have expand (r) : (const (frac u (B r)) : ParamFun E σ K) =
      ∑ s, (const (const (c r s)) : ParamOp E σ K) • standard u s := by
    rw [← zero_add u, ← power_mul_frac, ← hc, mul_sum, map_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [const_const_smul, standard, ← map_mul, Algebra.mul_smul_comm, power_mul_frac, Algebra.smul_def]
  refine Fintype.linearIndependent_iff.2 fun R hR r => ?_
  have vanish := Fintype.linearIndependent_iff.1 (linearIndependent_standard u) (fun s => ∑ r, c r s • R r) <| by
    rw [← hR]
    simp only [expand, smul_sum, sum_smul, ← mul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    rw [Algebra.smul_def, mul_comm]; rfl
  -- Each coefficient of the relation is a relation over `K`.
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  refine Fintype.linearIndependent_iff.1 hK (fun r => φ (R r)) ?_ r
  simp only [← hc, smul_sum, ← mul_smul]
  rw [sum_comm]
  refine sum_eq_zero fun s _ => ?_
  rw [← sum_smul, show ∑ r, φ (R r) * c r s = φ (∑ r, c r s • R r) by simp [mul_comm], vanish, map_zero, zero_smul]

end List123
