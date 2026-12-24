import ShiftConjugacy.Arithmetic.Orders
/-!
# The bounds are primitive recursive

Each bound in this folder is a formula in sums, products, powers and factorials. Given a rule for each of these
operations, the tactic `fun_prop` does the bookkeeping.
-/
namespace ShiftConjugacy.Arithmetic
open scoped Nat
variable {f g : ℕ → ℕ}

attribute [fun_prop] Primrec Primrec.id Primrec.const Primrec.comp

@[fun_prop] theorem primrec_add (hf : Primrec f) (hg : Primrec g) : Primrec fun n => f n + g n :=
  Primrec.nat_add.comp hf hg

@[fun_prop] theorem primrec_mul (hf : Primrec f) (hg : Primrec g) : Primrec fun n => f n * g n :=
  Primrec.nat_mul.comp hf hg

@[fun_prop] theorem primrec_pow (hf : Primrec f) (hg : Primrec g) : Primrec fun n => f n ^ g n :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp hf hg

@[fun_prop] theorem primrec_factorial : Primrec Nat.factorial :=
  (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp₂ (Primrec.succ.comp₂ .left) .right)).of_eq fun n => by
    induction n <;> simp_all [Nat.factorial]

/-! ## In the quotient by the radical -/

@[fun_prop] theorem primrec_inverseBound : Primrec inverseBound := by unfold inverseBound; fun_prop

@[fun_prop] theorem primrec_reducedBound : Primrec reducedBound := by
  unfold reducedBound splitBound minimaBound; fun_prop

@[fun_prop] theorem primrec_semisimpleBound : Primrec semisimpleBound := by
  unfold semisimpleBound shapeBound stepBound correctionBound equationBound solutionBound; fun_prop

@[fun_prop] theorem primrec_frameBound : Primrec frameBound := by
  unfold frameBound quotientBound operatorBound; fun_prop

/-! ## In the order -/

@[fun_prop] theorem primrec_basisBound : Primrec basisBound := by
  unfold basisBound dualBound tableBound gramBound; fun_prop

@[fun_prop] theorem primrec_liftedBound (_ : Primrec f) (_ : Primrec g) : Primrec fun n => liftedBound (f n) (g n) := by
  unfold liftedBound pairBound partnerBound lagBound liftBound projectBound shrinkBound periodBound solutionBound
  fun_prop

@[fun_prop] theorem primrec_orderBound : Primrec orderBound := by unfold orderBound vectorBound solutionBound; fun_prop

end ShiftConjugacy.Arithmetic
