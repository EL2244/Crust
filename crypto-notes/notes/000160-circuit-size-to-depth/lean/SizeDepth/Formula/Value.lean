import SizeDepth.Formula.Coordinates
import SizeDepth.Identity

/-! The formulas of `Procedure.lean` carry out the procedure of `Identity.lean`, so their total is the right bit. -/

noncomputable section

namespace SizeDepth.Shape

open Complexity Finset Expr
open scoped TensorProduct

variable (S : Shape) {ι : Type} {step : Program ι} {x : ι → Bool} {z : ℕ → Bool}

/-- The input as constants, and the bits of the blocks before `v` as formal variables. -/
def formalBefore (x : ι → Bool) (v : ℕ) : ι ⊕ Binary ℕ → MvPolynomial (ℕ × Fin S.W × Fin S.u) F2
  | .inl i => ofBit (x i)
  | .inr n => if n.val < v * S.b then .X (S.position n.val) else 0

/-- A computation of a program whose steps have depth at most `ℓ`, cut into blocks. -/
def blocks (computes : step.Computes x z) (shallow : ∀ n, (step n).cost 1 ≤ 1 * S.ℓ) : Blocks S.W S.u (2 ^ (3 * S.ℓ)) where
  value a := ofBit (z (S.number a))
  poly v j i := (step.blockPoly (v * S.b) S.b (j * S.u + i)).eval (S.formalBefore x v) fun _ => []
  degree v j i := by
    refine .sum fun y => (degree_eval ?_ _ _).mono (Nat.pow_le_pow_right two_pos ?_)
    · rintro (i | n) <;> rw [formalBefore]
      · cases x i; exacts [.zero, .one]
      · split_ifs with lt; exacts [.var (S.div_lt lt) le_rfl, .zero]
    · exact (Program.cost_blockTerm_le shallow S.b_le ..).trans (by have := S.three_le; omega)
  correct v j i := by
    rw [Expr.map_eval]
    exact computes.eval_blockPoly (by have := j.2; have := i.2; rw [b]; nlinarith) (fun i => map_ofBit ..)
      (fun n lt => by simp [formalBefore, lt, number_position]) _

/-- The unknowns do not depend on the candidate for a block, since that is summed over in each equation. -/
theorem eval_solve_update {A : Type} [CommRing A] (X : Leaf ι → A) (v : ℕ) (a : Leaf ι ⊕ Unknown) (γ : Guess → List Bool)
    (y : List Bool) : (S.solve step v a).eval X (Function.update γ .block y) = (S.solve step v a).eval X γ := by
  induction v using Nat.strongRecOn generalizing a with | _ v ih
  rcases a with _ | ⟨⟨v'⟩, ⟨j⟩, ⟨q⟩⟩ <;> rw [solve]
  · rfl
  split_ifs with earlier
  · simp [equation, register, divide, result, Program.blockPoly, rename, eval_sum, ih (v' - (S.K - 1)) (by omega)]
  · rfl

variable (step x) (P : Packing S.u)

/-- The value of `a` once the unknowns of the blocks before `v` are solved for. -/
def valueAt (v : ℕ) (a : Expr Guess (Leaf ι ⊕ Unknown)) (γ : Guess → List Bool) : ⨂[F2]^S.h P.F :=
  (a.subst (S.solve step v)).eval (S.leafValue P x) γ

/-- What block `v` finds in its register. -/
def contents (γ : Guess → List Bool) (v : ℕ) (j : Fin S.W) (q : Fin (2 * S.u)) : ⨂[F2]^S.h P.F :=
  S.valueAt step x P (v - (S.K - 1)) (S.equation step v j q) γ

/-- What it reads from there. -/
def guesses (γ : Guess → List Bool) : ℕ × Fin S.W × Fin S.u → ⨂[F2]^S.h P.F
  | (v, j, i) => if lt : v < S.h then ∑ q, P.factor ⟨v, lt⟩ (P.unpack i (P.β q)) * S.contents step x P γ v j q else 0

variable {S step x P} (explicit : P.Explicit) {γ : Guess → List Bool}
include explicit

theorem valueAt_read {v₀ : ℕ} (v : Fin S.h) (lt : v < v₀) (j : Fin S.W) (i : Fin S.u) (y : List Bool) :
    S.valueAt step x P v₀ (S.read v j i) (Function.update γ .block y) = S.guesses step x P γ (v, j, i) := by
  simp only [valueAt, read, register, subst_sumRange, subst_mul, subst_const, subst_var, eval_sumRange, eval_mul, eval_const,
    eval_solve_update, guesses, v.2, ↓reduceDIte]
  rw [sum_range]
  refine sum_congr rfl fun q _ => congrArg₂ _ ?_ (by rw [solve, ite_eq_left ⟨lt, j.2, q.2⟩]; rfl)
  rw [← P.β.sum_repr (P.unpack i _), map_sum, sum_range]
  refine sum_congr rfl fun p _ => ?_
  have leaf : S.leafValue P x (.inr (⟨v⟩, ⟨p⟩)) = P.factor v (P.β p) :=
    congrArg (PiTensorProduct.tprod F2) <| funext fun w => by by_cases eq : w = v <;> simp [eq, Fin.val_inj, P.β_zero]
  rw [solve, eval_var, leaf, map_smul, Algebra.smul_def, show P.β.repr _ p = _ from explicit.unpack p i q, map_sum]
  simp only [map_ofBit]

theorem valueAt_readBit {v₀ n : ℕ} (lt : n / S.b < v₀) (lt' : n / S.b < S.h) (y : List Bool) :
    S.valueAt step x P v₀ (S.readBit n) (Function.update γ .block y) = S.guesses step x P γ (S.position n) :=
  valueAt_read explicit ⟨_, lt'⟩ lt (S.position n).2.1 (S.position n).2.2 y

variable (computes : step.Computes x z) (shallow : ∀ n, (step n).cost 1 ≤ 1 * S.ℓ)

theorem valueAt_result (v : Fin S.h) (j : Fin S.W) (i : Fin S.u) :
    S.valueAt step x P (v + 1) (S.result step v j i) γ =
      MvPolynomial.aeval (S.guesses step x P γ) ((S.blocks computes shallow).poly v j i) := by
  rw [valueAt, result, subst_subst]
  refine Eq.trans ?_ (Expr.map_eval (step.blockPoly (v * S.b) S.b (j * S.u + i)) (S.formalBefore x v) (fun _ => [])
    (MvPolynomial.aeval (R := F2) (S.guesses step x P γ)).toRingHom).symm
  refine eval_subst_sum _ _ _ _ _ ?_ _
  rintro (i | n) y
  · rw [formalBefore, map_ofBit, guessesBefore, Sum.elim_inl, subst_var, solve]; rfl
  · rw [formalBefore, guessesBefore, Sum.elim_inr]
    split_ifs with lt
    · have := S.div_lt lt
      exact (valueAt_readBit explicit (by omega) (by omega) y).trans (MvPolynomial.aeval_X ..).symm
    · exact (map_zero _).symm

/-- When the summation variables hold the scalars `c` and the contents `τ`, the formulas carry out the procedure. -/
theorem isRun {c : Fin S.h → P.Fˣ} {τ : Fin S.K → Fin S.W → P.F}
    (scalars : γ .scalars = List.ofFn (concat P.bits S.h fun v => (c v : P.F)⁻¹))
    (registers : γ .registers = List.ofFn (concat (concat P.bits S.W) S.K τ)) :
    (S.blocks computes shallow).IsRun c τ (S.contents step x P γ) (S.guesses step x P γ) where
  start v j q := by
    rw [contents, valueAt, equation, ite_eq_left v.2, subst_guess, eval_guess, registers,
      getD_concat _ _ _ (by have := j.2; have := q.2; nlinarith), getD_concat _ _ _ q.2, ← P.ofBit_bits, map_ofBit]
  read v j i := dite_eq_left v.2
  update v j p := by
    have divide (q : Fin (2 * S.u)) : P.bit p (P.β q / c v) =
        ∑ r : Fin (2 * S.u), ofBit ((γ .scalars).getD (v * (2 * S.u) + r) false) * ofBit (rootBit S.u p (q + r)) := by
      rw [div_eq_mul_inv]
      refine (P.sum_bit_smul (P.bit p ∘ₗ LinearMap.mulLeft F2 (P.β q)) _).symm.trans (sum_congr rfl fun r _ => ?_)
      rw [scalars, getD_concat _ _ _ r.2, P.ofBit_bits, ← explicit.mul]
      rfl
    have own (q : Fin (2 * S.u)) :
        (S.solve step (v + 1) (.inr (⟨v⟩, ⟨j⟩, ⟨q⟩))).eval (S.leafValue P x) γ = S.contents step x P γ v j q := by
      rw [solve, ite_eq_left ⟨Nat.lt_succ_self _, j.2, q.2⟩]; rfl
    rw [contents, equation, ite_eq_right (by omega), Nat.add_sub_cancel, show v + S.K - (S.K - 1) = v + 1 by have := S.pos; omega]
    simp only [← valueAt_result explicit computes shallow, divide, explicit.pack, Algebra.smul_def, map_sum, map_mul, map_ofBit]
    simp only [valueAt, Shape.divide, register, subst_sumRange, subst_mul, subst_add, subst_const, subst_guess, subst_var,
      eval_sumRange, eval_mul, eval_add, eval_const, eval_guess, sum_range, own]

include computes shallow

/-- **The formula computes the bit `n`**, if the field is large enough for the degree. -/
theorem coord_total (large : (1 + S.K * S.W * (2 * S.u)) * (2 ^ (3 * S.ℓ)) ^ S.H ≤ 2 ^ S.u) {n : ℕ} (lt : n < S.h * S.b) :
    P.coord 0 ((S.total step n).eval (S.leafValue P x) γ) = ofBit (z n) := by
  have nonzero (μ : Fin S.h → P.F) :
      S.nonzero.eval (S.leafValue P x) (Function.update γ .scalars (List.ofFn (concat P.bits S.h μ))) =
        algebraMap F2 _ (∏ v, if μ v ≠ 0 then 1 else 0) := by
    have (v : _) : (if μ v ≠ 0 then 1 else 0) = 1 + ∏ q, (1 + P.bit q (μ v)) := by
      rw [← F2.prod_eq_ite _ _ (c := μ v = 0) (by simp [P.eq_zero_iff])]
      by_cases zero : μ v = 0 <;> simp [zero]; rfl
    simp only [this, Shape.nonzero, eval_prodRange, eval_add, eval_one, eval_guess, prod_range, Function.update_self,
      getD_concat _ _ _ (Fin.isLt _), ← P.ofBit_bits, map_prod, map_add, map_one, map_ofBit]
  let env (c : Fin S.h → P.Fˣ) (τ : Fin S.K → Fin S.W → P.F) : Guess → List Bool :=
    Function.update (Function.update γ .scalars (List.ofFn (concat P.bits S.h fun v => (c v : P.F)⁻¹))) .registers
      (List.ofFn (concat (concat P.bits S.W) S.K τ))
  have identity := (S.blocks computes shallow).value_eq_sum (out := S.position n) (S.div_lt lt) large
    fun c τ => isRun (γ := env c τ) (c := c) (τ := τ) explicit computes shallow rfl rfl
  rw [show ofBit (z n) = (S.blocks computes shallow).value (S.position n) by simp only [blocks, number_position], identity,
    total, eval_sum, ← (concat P.bits S.h).sum_comp, map_sum]
  refine (Fintype.sum_of_injective (fun (c : Fin S.h → P.Fˣ) v => (c v : P.F)⁻¹)
    (fun _ _ eq => funext fun v => Units.ext (inv_injective (congrFun eq v))) _ _ (fun μ zero => ?_) fun c => ?_).symm
  · rw [eval_mul, nonzero, Fintype.prod_boole, ite_eq_right fun ne => zero ⟨fun v => (Units.mk0 _ (ne v))⁻¹, by simp⟩,
      map_zero, zero_mul, map_zero]
  · rw [eval_mul, nonzero, prod_eq_one (by simp), map_one, one_mul, eval_sum,
      ← (concat (concat P.bits S.W) S.K).sum_comp, map_sum]
    refine sum_congr rfl fun τ _ => congrArg _ (congrArg₂ _ ?_ ?_)
    · have := valueAt_readBit (step := step) (x := x) (γ := env c τ) explicit ((S.div_lt lt).trans_le (Nat.le_add_right _ S.K))
        (S.div_lt lt) (env c τ .block)
      rw [Function.update_eq_self] at this
      exact this.symm
    · simp only [register, subst_prodRange, subst_add, subst_one, subst_var, eval_prodRange, eval_add, eval_one, prod_range]
      refine prod_congr rfl fun κ _ => prod_congr rfl fun j _ => prod_congr rfl fun q _ => ?_
      rw [solve, ite_eq_left ⟨Nat.add_lt_add_left κ.2 _, j.2, q.2⟩]
      rfl

end SizeDepth.Shape
