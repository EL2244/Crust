import Superquadratic.Definitions.Tseitin
import Superquadratic.Definitions.Denial
/-!
# Parentheses

The balanced disjunction has logarithmic depth. Any other order or placement of parentheses gives a formula of the same size
that denies the same constraints.
-/
namespace Superquadratic
open ProofSystems.Frege
variable {V W : Type} {l : List (Formula V)} {A A' : Formula V}

/-! ## The balanced disjunction -/

theorem disjuncts_pairUp (k : ℕ) (l : List (Formula V)) :
    (pairUp^[k] l).flatMap Formula.disjuncts = l.flatMap Formula.disjuncts := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    fun_induction pairUp l <;> simp [Formula.disjuncts, *]

theorem nesting_pairUp {d : ℕ} (h : ∀ A ∈ l, nesting A ≤ d) (k : ℕ) : ∀ A ∈ pairUp^[k] l, nesting A ≤ d + k := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize pairUp^[k] l = l' at ih
    fun_induction pairUp l' <;> grind [nesting]

/-- For n formulas, ⌊log n⌋ + 1 rounds of pairing are enough. -/
theorem iterate_pairUp (h : l ≠ []) : pairUp^[Nat.log 2 l.length + 1] l = [balancedOr l] := by
  have enough (k) (l : List (Formula V)) (pos : 0 < l.length) (le : l.length ≤ 2 ^ k) : pairUp^[k] l = [balancedOr l] := by
    rcases l with _ | ⟨A, _ | ⟨B, rest⟩⟩
    · exact nomatch pos
    · rw [balancedOr]; exact Function.iterate_fixed rfl k
    induction k generalizing A B rest with
    | zero => simp at le
    | succ k ih =>
      have := length_pairUp (A :: B :: rest)
      rw [Function.iterate_succ_apply, balancedOr]
      generalize pairUp (A :: B :: rest) = l' at this
      rcases l' with _ | ⟨A', _ | ⟨B', rest'⟩⟩
      · simp only [List.length_nil] at this; omega
      · rw [balancedOr]; exact Function.iterate_fixed rfl k
      · exact ih A' B' rest' (by omega) (by omega)
  exact enough _ l (List.length_pos_iff.2 h) (Nat.lt_pow_succ_log_self one_lt_two _).le

theorem balancedOr_eq (l : List (Formula V)) :
    balancedOr l = (pairUp^[Nat.log 2 l.length + 1] l).headD (.const false) := by
  rcases eq_or_ne l [] with rfl | h
  · rw [balancedOr, Function.iterate_fixed rfl]; rfl
  · rw [iterate_pairUp h]; rfl

theorem disjuncts_balancedOr (h : l ≠ []) : (balancedOr l).disjuncts = l.flatMap Formula.disjuncts := by
  rw [← disjuncts_pairUp (Nat.log 2 l.length + 1), iterate_pairUp h, List.flatMap_singleton]

theorem nesting_balancedOr_le {d : ℕ} (h : l ≠ []) (hd : ∀ A ∈ l, nesting A ≤ d) :
    nesting (balancedOr l) ≤ d + (Nat.log 2 l.length + 1) :=
  nesting_pairUp hd _ _ (by rw [iterate_pairUp h]; exact List.mem_singleton_self _)

/-! ## What depends only on the terms -/

theorem size_eq_sum_disjuncts (A : Formula V) : A.size + 1 = (A.disjuncts.map (·.size + 1)).sum := by
  induction A <;> simp_all [Formula.disjuncts, Formula.size]; omega

theorem size_eq_sum_conjuncts (A : Formula V) : A.size + 1 = ((conjuncts A).map (·.size + 1)).sum := by
  induction A <;> simp_all [conjuncts, Formula.size]; omega

theorem vars_subst_eq_conjuncts (σ : V → Formula W) (A : Formula V) :
    (A.subst σ).vars = (conjuncts A).flatMap fun B => (B.subst σ).vars := by
  induction A with
  | and A B ihA ihB => simp [conjuncts, Formula.subst, Formula.vars, ← ihA, ← ihB]
  | _ => simp [conjuncts]

theorem eval_eq_all_conjuncts (x : V → Bool) (A : Formula V) : A.eval x = (conjuncts A).all (·.eval x) := by
  induction A with
  | and A B ihA ihB => simp only [conjuncts, Formula.eval, List.all_append, ← ihA, ← ihB]
  | _ => simp [conjuncts]

theorem size_eq_of_perm (h : (terms A').Perm (terms A)) : A'.size = A.size := by
  have size (A : Formula V) : A.size + 1 = ((terms A).map fun t => (t.map (·.size + 1)).sum).sum := by
    rw [size_eq_sum_disjuncts, terms, List.map_map]
    exact congrArg _ (List.map_congr_left fun D _ => size_eq_sum_conjuncts D)
  exact Nat.succ_injective ((size A').trans (((h.map _).sum_eq).trans (size A).symm))

theorem Denies.of_perm {A A' : Formula ℕ} {constraints : List (Formula V)} {r : ℕ} (h : Denies A constraints r)
    (perm : (terms A').Perm (terms A)) : Denies A' constraints r := by
  obtain ⟨meaning, small, h⟩ := h
  refine ⟨meaning, small, fun D' hD' => ?_⟩
  obtain ⟨D, hD, same⟩ := List.mem_map.1 (perm.subset (List.mem_map_of_mem hD'))
  have size : D'.size = D.size :=
    Nat.succ_injective ((size_eq_sum_conjuncts D').trans (same ▸ (size_eq_sum_conjuncts D).symm))
  have vars : (D'.subst meaning).vars = (D.subst meaning).vars := by
    rw [vars_subst_eq_conjuncts, ← same, ← vars_subst_eq_conjuncts]
  have eval (x) : (D'.subst meaning).eval x = (D.subst meaning).eval x := by
    rw [Formula.eval_subst, Formula.eval_subst, eval_eq_all_conjuncts, ← same, ← eval_eq_all_conjuncts]
  simpa only [size, vars, eval] using h D hD

end Superquadratic
