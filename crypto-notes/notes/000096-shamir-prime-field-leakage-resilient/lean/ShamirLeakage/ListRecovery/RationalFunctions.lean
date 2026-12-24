import ShamirLeakage.ListRecovery.Taylor

/-!
# The field of rational functions

The field `F(X)`, with the usual derivative and the point `X`, is the setting for which the other files are meant.
-/

namespace ShamirLeakage.ListRecovery

open Polynomial

variable {F : Type} [Field F]

local notation "ι" => algebraMap F[X] (RatFunc F)

/-- The derivative of polynomials extends to rational functions, because differentials commute with localization. -/
theorem exists_derivative : ∃ d : Derivation F (RatFunc F) (RatFunc F), ∀ f, d (ι f) = ι (derivative f) := by
  have : Algebra.FormallyEtale F[X] (RatFunc F) := .of_isLocalization (nonZeroDivisors F[X])
  have base := KaehlerDifferential.isBaseChange_of_formallyEtale F F[X] (RatFunc F)
  refine ⟨(base.lift (mkDerivation F (1 : RatFunc F)).liftKaehlerDifferential).compDer (KaehlerDifferential.D F _),
    fun f => (congrArg (base.lift _) (KaehlerDifferential.map_D F F F[X] (RatFunc F) f).symm).trans ?_⟩
  rw [base.lift_eq, Derivation.liftKaehlerDifferential_comp_D, mkDerivation_apply, Algebra.algebraMap_eq_smul_one]

/-- Every quotient of polynomials can be put in lowest terms, with the same values where it was regular. -/
theorem exists_isFraction {d : Derivation F (RatFunc F) (RatFunc F)} (usual : ∀ f, d (ι f) = ι (derivative f))
    {g q : F[X]} {a b : ℕ} (nonzero : q ≠ 0) (hg : g.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    ∃ g' q', IsFraction d .X a b (ι g / ι q) g' q' ∧
      ∀ z, q.eval z ≠ 0 → g'.eval (RatFunc.C z) = RatFunc.C (g.eval z / q.eval z) * q'.eval (RatFunc.C z) := by
  set φ := ι g / ι q with hφ
  have generic (f : F[X]) : (f.map RatFunc.C).eval RatFunc.X = ι f :=
    (eval_map_algebraMap f _).trans (RatFunc.aeval_X_left_eq_algebraMap f)
  have osculates (f : F[X]) (n) : Osculates d .X n (f.map RatFunc.C) ((f.map RatFunc.C).eval .X) := by
    rintro j -
    induction j generalizing f with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_map, ih, generic, generic, usual]
  have shorter : φ.num.natDegree ≤ g.natDegree := by
    obtain zero | ne := eq_or_ne g 0
    · simp [hφ, zero]
    · exact natDegree_le_of_dvd (RatFunc.num_div_dvd g nonzero) ne
  have regular := RatFunc.algebraMap_ne_zero φ.denom_ne_zero
  refine ⟨φ.num.map RatFunc.C, φ.denom.map RatFunc.C, ?_, fun z hz => ?_⟩
  · exact {
      coprime := (isCoprime_map RatFunc.C).2 φ.isCoprime_num_denom
      num_le := natDegree_map_le.trans (shorter.trans hg)
      den_le := natDegree_map_le.trans ((natDegree_le_of_dvd (RatFunc.denom_div_dvd g q) nonzero).trans hq)
      regular := by rwa [generic]
      value := by rw [generic, generic, ← div_eq_iff regular, φ.num_div_denom]
      num_osculates := osculates _
      den_osculates := osculates _ }
  · have cross := congrArg (eval z) ((RatFunc.num_mul_eq_mul_denom_iff nonzero).2 hφ)
    rw [eval_mul, eval_mul, ← eq_div_iff hz, mul_div_right_comm] at cross
    rw [eval_map_apply, eval_map_apply, cross, map_mul]

end ShamirLeakage.ListRecovery
