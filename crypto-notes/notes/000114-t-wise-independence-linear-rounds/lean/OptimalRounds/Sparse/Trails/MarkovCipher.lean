import OptimalRounds.Sparse.Masks

/-!
# Differences and masks follow Markov chains

With independent round keys, the expected differential probabilities of `r` rounds form the `r`-th power of the matrix
for one round (Lai, Massey and Murphy). So do the expected linear potentials (Nyberg's linear hull theorem). Both
matrices are doubly stochastic, and inverting the round transposes them. Nothing here depends on the form of the round.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Finset AESIndependence
open scoped Matrix

/-! ## Taking off the last round -/

section

variable {V : Type} [Fintype V] [AddCommGroup V] (R : Perm V) (r : ℕ) (φ : (V → V) → ℝ)

theorem ex_iterated_zero : (iterated R 0).ex φ = (unif V).ex fun u => φ fun x => x + u := by
  rw [iterated, withRandomKeys, ex_law, unif_fun]
  exact Law.ex_pi_apply (fun _ : Fin 1 => unif V) 0 fun u => φ fun x => x + u

theorem ex_iterated_succ :
    (iterated R (r + 1)).ex φ = (iterated R r).ex fun e => (unif V).ex fun u => φ fun x => R (e x) + u := by
  simp only [iterated, withRandomKeys, ex_law]
  rw [unif_fun, Law.iid, Law.pi_finSnoc, Law.ex_bind, ← Law.iid, ← unif_fun]
  simp only [Law.ex_map, keyAlternating, Fin.snoc_last, Fin.init_snoc]
  rfl

/-- One more uniform key at the end changes nothing. -/
theorem ex_iterated_add_key :
    ((iterated R r).ex fun e => (unif V).ex fun u => φ fun x => e x + u) = (iterated R r).ex φ := by
  have absorb (e : V → V) (v : V) :
      ((unif V).ex fun u => φ fun x => e x + v + u) = (unif V).ex fun u => φ (e · + u) := by
    simpa only [add_assoc] using ex_unif_comp (law_add_left v) fun u => φ (e · + u)
  cases r <;> simp only [ex_iterated_zero, ex_iterated_succ, absorb, Law.ex_const]

end

variable {Pos : Type} [Fintype Pos] {b : ℕ}

/-- The differential probabilities of a map. -/
def differenceMatrix (e : State Pos b → State Pos b) : Matrix (State Pos b) (State Pos b) ℝ :=
  .of fun δ δ' => (unif (State Pos b)).pr fun x => e x + e (x + δ) = δ'

/-- The linear potentials of a map. -/
def potentialMatrix (e : State Pos b → State Pos b) : Matrix (State Pos b) (State Pos b) ℝ :=
  .of fun α β => correlation e α β ^ 2

theorem differenceMatrix_apply (e : State Pos b → State Pos b) (δ δ' : State Pos b) :
    differenceMatrix e δ δ' = (unif (State Pos b)).pr fun x => e x + e (x + δ) = δ' := rfl

theorem potentialMatrix_apply (e : State Pos b → State Pos b) (α β : State Pos b) :
    potentialMatrix e α β = correlation e α β ^ 2 := rfl

variable (R : Perm (State Pos b))

theorem differenceMatrix_inv : differenceMatrix ⇑R⁻¹ = (differenceMatrix R)ᵀ := by
  refine Matrix.ext fun δ' δ => (pr_unif_equiv R _).symm.trans (Law.pr_congr _ fun x => ?_)
  rw [state_add_eq_iff, state_add_eq_iff, Perm.inv_def, symm_apply_apply, symm_apply_eq, eq_comm]

theorem potentialMatrix_inv : potentialMatrix ⇑R⁻¹ = (potentialMatrix R)ᵀ :=
  Matrix.ext fun α β => congrArg (· ^ 2) (correlation_inv α β R)

variable [DecidableEq Pos]

theorem differenceMatrix_mem_doublyStochastic : differenceMatrix R ∈ doublyStochastic ℝ (State Pos b) := by
  have row (R : Perm (State Pos b)) (δ) : ∑ δ', differenceMatrix R δ δ' = 1 := (law fun x => R x + R (x + δ)).sum_pr
  refine mem_doublyStochastic_iff_sum.2 ⟨fun _ _ => Law.pr_nonneg _ _, row R, ?_⟩
  simpa only [differenceMatrix_inv, Matrix.transpose_apply] using row R⁻¹

theorem potentialMatrix_mem_doublyStochastic : potentialMatrix R ∈ doublyStochastic ℝ (State Pos b) := by
  have column (R : Perm (State Pos b)) (β) : ∑ α, potentialMatrix R α β = 1 := sum_correlation_sq R β
  refine mem_doublyStochastic_iff_sum.2 ⟨fun _ _ => sq_nonneg _, ?_, column R⟩
  simpa only [potentialMatrix_inv, Matrix.transpose_apply] using column R⁻¹

/-- **A Markov cipher.** The key before a round makes the pair of states uniform among those with its difference. -/
theorem pr_difference_iterated (r : ℕ) (x x' Δ : State Pos b) :
    ((iterated R r).pr fun e => e x + e x' = Δ) = (differenceMatrix R ^ r) (x + x') Δ := by
  have cancel (y y' u : State Pos b) : y + u + (y' + u) = y + y' := by
    rw [add_add_add_comm, ZModModule.add_self, add_zero]
  induction r generalizing Δ with
  | zero => simp only [Law.pr_eq, ex_iterated_zero, cancel, Law.ex_const, pow_zero, Matrix.one_apply]
  | succ r ih =>
    have one_round (y y' : State Pos b) :
        ((unif (State Pos b)).ex fun u => if R (y + u) + R (y' + u) = Δ then 1 else 0) =
          differenceMatrix R (y + y') Δ := by
      rw [differenceMatrix_apply, ← pr_unif_comp (law_add_left y), Law.pr_eq]
      simp only [add_add_add_comm y _ y y', ZModModule.add_self, zero_add, add_comm y']
    calc ((iterated R (r + 1)).pr fun e => e x + e x' = Δ)
        = ((iterated R r).map fun e => e x + e x').ex fun δ => differenceMatrix R δ Δ := by
          simp only [Law.pr_eq, ex_iterated_succ, cancel, Law.ex_const]
          rw [← ex_iterated_add_key]
          simp only [one_round, Law.ex_map]
      _ = _ := by rw [Law.ex_eq_sum]; simp only [Law.pr_map, ih, pow_succ, Matrix.mul_apply]

/-- **The linear hull theorem.** The key before a round gives uncorrelated signs to the masks. -/
theorem elp_iterated (r : ℕ) (α β : State Pos b) : elp (iterated R r) α β = (potentialMatrix R ^ r) α β := by
  have last_key (e : State Pos b → State Pos b) (β u) : correlation (e · + u) α β ^ 2 = correlation e α β ^ 2 := by
    rw [correlation_add_key, mul_pow, character_sq, mul_one]
  induction r generalizing β with
  | zero =>
    simp only [elp, ex_iterated_zero, last_key fun x => x, Law.ex_const]
    simp [correlation, ex_character_mul, Matrix.one_apply]
  | succ r ih =>
    have one_round (e : State Pos b → State Pos b) :
        ((unif (State Pos b)).ex fun u => correlation (fun x => R (e x + u)) α β ^ 2) =
          ∑ γ, correlation e α γ ^ 2 * potentialMatrix R γ β := by
      simp only [correlation_comp (e · + _) α β R, correlation_add_key, mul_right_comm _ (character _ _),
        ex_sum_character_sq, mul_pow, potentialMatrix_apply]
    simp only [elp, ex_iterated_succ, last_key, Law.ex_const]
    rw [← ex_iterated_add_key, pow_succ _ r, Matrix.mul_apply]
    simp only [one_round, Law.ex_sum, Law.ex_mul_const, ← ih, elp]

end OptimalRounds.Sparse
