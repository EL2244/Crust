import MinimumBisection.Equations

/-!
# Random equations of a fixed arity

Both of our systems are mixtures of four tests, where a test is a random equation of a fixed arity.
-/

noncomputable section

namespace MinimumBisection

open Complexity Finset

variable {n r : ℕ} {U K : Type}

/-- The equation whose variables are the entries of a table. -/
def Equation.ofTable (var : Fin n → Fin r → U) (rhs : ZMod 2) : Equation (n * r) U :=
  ⟨fun j => var (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2, rhs⟩

@[simp] theorem Equation.ofTable_var (var : Fin n → Fin r → U) (rhs : ZMod 2) (i : Fin n) (c : Fin r) :
    (ofTable var rhs).var (finProdFinEquiv (i, c)) = var i c := by
  simp only [ofTable, Equiv.symm_apply_apply]

theorem violates_ofTable {A : U → ZMod 2} {var : Fin n → Fin r → U} {rhs : ZMod 2} :
    Violates A (.ofTable var rhs) ↔ ∑ i, ∑ c, A (var i c) ≠ rhs := by
  rw [Violates, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equation.ofTable_var]
  rfl

/-- Choose a test at random, and run it. -/
def mixture {arity : K → ℕ} (choice : Law K) (T : ∀ t, Law (Equation (arity t) U)) : System U :=
  choice.bind fun t => (T t).map fun E => ⟨arity t, E⟩

/-- The probability that a random equation has a repeated variable. -/
def repeats (S : System U) : ℝ := S.pr fun E => ¬Function.Injective E.2.var

theorem pr_not_injective_le {T : Law (Equation n U)} {ε : ℝ}
    (h : ∀ i j, i < j → (T.pr fun E => E.var i = E.var j) ≤ ε) :
    (T.pr fun E => ¬Function.Injective E.var) ≤ #(pairs n) * ε := by
  refine (T.pr_mono fun E hE => ?_).trans
    (T.pr_exists_mem_le_card_mul (pairs n) fun p hp => h p.1 p.2 (mem_filter.1 hp).2)
  contrapose! hE
  exact .of_lt_imp_ne fun i j lt => hE (i, j) (mem_filter.2 ⟨mem_univ _, lt⟩)

variable [Finite U] [Nonempty U] {T : Law (Equation n U)}

/-- Each variable of the test, taken alone, is uniformly distributed. -/
def UniformVariables (T : Law (Equation n U)) : Prop :=
  ∀ i (φ : U → ℝ), (T.ex fun E => φ (E.var i)) = (unif U).ex φ

/-- Such a test treats two assignments at distance `δ` alike, except with probability `n δ`. -/
theorem UniformVariables.pr_violates_le (h : UniformVariables T) (A A' : U → ZMod 2) :
    T.pr (Violates A') ≤ T.pr (Violates A) + n * (unif U).pr fun u => A u ≠ A' u := by
  have differ : (T.pr fun E => ∃ i, A (E.var i) ≠ A' (E.var i)) ≤ Fintype.card (Fin n) * (unif U).pr fun u => A u ≠ A' u :=
    T.pr_exists_le_card_mul_const fun i => by
      rw [Law.pr_eq, Law.pr_eq, h i fun u => if A u ≠ A' u then 1 else 0]
  rw [Fintype.card_fin] at differ
  refine (T.pr_le_add fun E bad => or_iff_not_imp_right.2 fun same => ?_).trans (add_le_add le_rfl differ)
  rwa [Violates, sum_congr rfl fun i _ => not_not.1 (not_exists.1 same i)]

end MinimumBisection
