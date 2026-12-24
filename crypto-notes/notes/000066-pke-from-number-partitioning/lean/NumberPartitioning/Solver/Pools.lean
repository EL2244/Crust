import NumberPartitioning.Solver.Basic
import NumberPartitioning.Scheme.Range
import NumberPartitioning.Background.Retry
import NumberPartitioning.Background.Polynomial
import Shared.Probability.LeftoverHash
import Shared.Probability.RandomLinear
import Shared.Probability.Part

/-!
# Pools (Lemma 5.3)

A circuit that rarely solves `⟨x, a⟩ = t` needs many attempts, and fresh numbers for each would make the list too long. So
the list is split into pools, one for each entry of `a` and one for `t`, and each attempt gets a new random subset sum from
every pool.
-/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography Finset

namespace Pools
variable {ι : Type} {q l K T m : ℕ}

def subsetSum (pool : Fin l → ZMod q) (subset : Fin l → Bool) : ZMod q := ∑ i, if subset i then pool i else 0

/-- One subset of each pool. The pool `none` supplies the target. -/
abbrev Subsets (ι : Type) (l : ℕ) : Type := Option ι → Fin l → Bool

/-- The question `(a, t)` of one attempt. -/
def question (a : Option ι × Fin l → ZMod q) (σ : Subsets ι l) : (ι → ZMod q) × ZMod q :=
  (fun j => subsetSum (fun i => a (some j, i)) (σ (some j)), subsetSum (fun i => a (none, i)) (σ none))

/-- Each chosen number gets the coefficient of its pool, which for the target is `-1`. -/
def spread (σ : Subsets ι l) (x : ι → Coeff K) (p : Option ι × Fin l) : Coeff K :=
  if σ p.1 p.2 then p.1.elim (.ofInt K (-1)) x else 0

variable [Fintype ι]

/-- The solver makes one attempt for each of the subsets `σ t`, and returns the first relation. -/
def solver (S : (ι → ZMod q) × ZMod q → Law (ι → Coeff K)) (σ : Fin T → Subsets ι l) : Solver q (Option ι × Fin l) K :=
  withCalls S (fun a t => question a (σ t)) fun a x => firstSuccess (IsRelation a) fun t => spread (σ t) (x t)

/-- A solution gives a relation, unless the subset for the target is empty. -/
theorem isRelation_spread (hK : 1 ≤ K) {a : Option ι × Fin l → ZMod q} {σ : Subsets ι l} {x : ι → Coeff K}
    (solves : combination x (question a σ).1 = (question a σ).2) (nonempty : σ none ≠ fun _ => false) :
    IsRelation a (spread σ x) := by
  have minus : (Coeff.ofInt K (-1)).val = -1 := Coeff.val_ofInt (abs_le.2 (by omega))
  obtain ⟨i, chosen⟩ := Function.ne_iff.1 nonempty
  refine ⟨⟨(none, i), by rw [spread, ite_eq_left (by simpa using chosen)]; simp [minus]⟩, ?_⟩
  have pool (j : Option ι) : ∑ i, ((spread σ x (j, i)).val : ZMod q) * a (j, i) =
      (j.elim (.ofInt K (-1)) x).val * subsetSum (fun i => a (j, i)) (σ j) := by
    rw [subsetSum, mul_sum]
    exact sum_congr rfl fun i _ => by by_cases h : σ j i <;> simp [spread, h]
  rw [combination, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [pool, Option.elim, minus, Int.cast_neg, Int.cast_one, neg_one_mul]
  exact neg_add_eq_zero.2 solves.symm

variable [NeZero q]

/-! ## Subset sums of most pools are nearly uniform -/

/-- The total distance from uniform of the pools' random subset sums. -/
def defect (a : Option ι × Fin l → ZMod q) : ℝ := ∑ j, statDist (law (subsetSum fun i => a (j, i))) (unif (ZMod q))

theorem isUniversalHash_subsetSum : (law (subsetSum (l := l) (q := q))).IsUniversalHash := by
  refine isUniversalHash_of_law_sub fun σ σ' ne => ?_
  obtain ⟨j, differs⟩ := Function.ne_iff.1 ne
  let sum (σ : Fin l → Bool) : (Fin l → ZMod q) →+ ZMod q := .mk' (subsetSum · σ) fun a b => by
    simp only [subsetSum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  have single (σ : Fin l → Bool) (v : ZMod q) : sum σ (Pi.single j v) = if σ j then v else 0 :=
    (sum_eq_single_of_mem j (mem_univ j) fun i _ hi => by simp [hi]).trans (by simp)
  refine law_of_surjective (sum σ - sum σ') fun v => ⟨Pi.single j (if σ j then v else -v), ?_⟩
  change sum σ _ - sum σ' _ = v
  rw [single, single]
  revert differs
  cases σ j <;> cases σ' j <;> simp

/-- By the leftover hash lemma, the subset sums of a pool of `5m` numbers have mean distance at most `2 ^ (-2m)` from
uniform. -/
theorem ex_statDist_le (hq : q ≤ 2 ^ m) :
    ((unif (Fin (5 * m) → ZMod q)).ex fun pool => statDist (law (subsetSum pool)) (unif (ZMod q))) ≤ (1 / 2 ^ m) ^ 2 := by
  have subsets : (unif (Fin (5 * m) → Bool)).collision ≤ 1 / (2 ^ m) ^ 5 := Law.collision_le _ fun σ => by
    rw [mass_unif, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul', Nat.cast_pow, Nat.cast_ofNat]
  refine (isUniversalHash_subsetSum.ex_statDist_le (unif _)).trans ((half_le_self (Real.sqrt_nonneg _)).trans ?_)
  rw [Real.sqrt_le_left (by positivity), ZMod.card]
  exact (mul_le_mul (show (q : ℝ) ≤ 2 ^ m by exact_mod_cast hq) subsets (Law.collision_nonneg _) (by positivity)).trans
    (le_of_eq (by field_simp))

theorem pr_large_defect (hq : q ≤ 2 ^ m) :
    ((unif (Option ι × Fin (5 * m) → ZMod q)).pr fun a => 1 / 2 ^ m < defect a) ≤ (Fintype.card ι + 1) / 2 ^ m := by
  refine (Law.pr_gt_le _ (fun a => sum_nonneg fun j _ => statDist_nonneg _ _) (by positivity)).trans ?_
  have pool (j : Option ι) := (ex_unif_comp (law_restrict (Ω := ZMod q) (e := fun i : Fin (5 * m) => (j, i))
    (Prod.mk_right_injective j)) _).trans_le (ex_statDist_le hq)
  rw [div_le_iff₀ (by positivity), Law.ex_sum]
  refine (sum_le_sum fun j _ => pool j).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_option, nsmul_eq_mul, Nat.cast_succ]
  ring

/-! ## Many attempts -/

variable (S : (ι → ZMod q) × ZMod q → Law (ι → Coeff K))

/-- One attempt with random subsets. -/
def attempt (a : Option ι × Fin l → ZMod q) : Law (Option ι × Fin l → Coeff K) :=
  (unif (Subsets ι l)).bind fun σ => (S (question a σ)).map (spread σ)

/-- On fixed pools, an attempt does almost as well as on uniform questions. -/
theorem solutionRate_le (hK : 1 ≤ K) (a : Option ι × Fin l → ZMod q) :
    solutionRate S ≤ (attempt S a).pr (IsRelation a) + 1 / 2 ^ l + defect a := by
  have close : Close (defect a) (law (question a)) (unif _) := by
    have sums := (Close.pi fun j => close_statDist (law (subsetSum fun i => a (j, i))) (unif (ZMod q))).map
      fun u => (fun j => u (some j), u none)
    rwa [← law_pi_eq_pi, ← unif_pi, unif_map, law_bijective (e := fun u : Option ι → ZMod q => (fun j => u (some j), u none))
      (Prod.swap_bijective.comp (Equiv.piOptionEquivProd (β := fun _ => ZMod q)).bijective)] at sums
  have near := (abs_le.1 (close.abs_ex_sub_le (φ := fun v => (S v).pr fun x => combination x v.1 = v.2)
    (fun _ => Law.pr_nonneg _ _) fun _ => Law.pr_le_one _ _)).1
  let run := (unif (Subsets ι l)).bind fun σ => (S (question a σ)).map (Prod.mk σ)
  have solved : ((law (question a)).ex fun v => (S v).pr fun x => combination x v.1 = v.2) ≤
      (attempt S a).pr (IsRelation a) + run.pr fun v => v.1 none = fun _ => false :=
    run.pr_le_add (E := fun v => combination v.2 (question a v.1).1 = (question a v.1).2)
      (F := fun v => IsRelation a (spread v.1 v.2)) fun v solves => or_iff_not_imp_right.2 (isRelation_spread hK solves)
  have empty : (run.pr fun v => v.1 none = fun _ => false) = 1 / 2 ^ l := by
    have subset : (run.map fun v => v.1 none) = unif (Fin l → Bool) := by
      simp only [run, Law.bind_map, Law.map_map, Law.map_const]
      exact law_apply (K := fun _ : Option ι => Fin l → Bool) none
    rw [← Law.mass_map run (fun v => v.1 none), subset]
    simp [mass_unif]
  rw [solutionRate]
  linarith

/-- With random subsets, the attempts are independent. -/
theorem ex_failureRate_le : ((unif (Fin T → Subsets ι l)).ex fun σ => failureRate (solver S σ)) ≤
    (unif (Option ι × Fin l → ZMod q)).ex fun a => ((attempt S a).iid (Fin T)).pr fun y => ∀ t, ¬IsRelation a (y t) := by
  simp only [failureRate]
  rw [Law.ex_comm, unif_fun (Fin T)]
  refine Law.ex_mono _ fun a => ?_
  simp only [attempt, solver, withCalls, Law.iid, Law.pi_bind, Law.pi_map, Law.pr_bind, Law.pr_map]
  exact Law.ex_mono _ fun σ => Law.pr_mono _ fun x fails t succeeds => fails (firstSuccess_spec t succeeds)

/-- Some fixed subsets make the solver almost always succeed. -/
theorem exists_subsets (hK : 1 ≤ K) (hq : q ≤ 2 ^ m) (noticeable : 4 * (1 / 2 ^ m) ≤ solutionRate S)
    (enough : 2 * m ≤ T * solutionRate S) :
    ∃ σ : Fin T → Subsets ι (5 * m), failureRate (solver S σ) ≤ 1 / 2 ^ m + (Fintype.card ι + 1) / 2 ^ m := by
  obtain ⟨σ, best⟩ := (unif (Fin T → Subsets ι (5 * m))).exists_le_ex fun σ => failureRate (solver S σ)
  refine ⟨σ, best.trans ((ex_failureRate_le S).trans (le_trans ?_ (add_le_add le_rfl (pr_large_defect hq))))⟩
  refine Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one _ _) fun a good => pr_all_fail_le _ _ ?_
  have empty : (1 : ℝ) / 2 ^ (5 * m) ≤ 1 / 2 ^ m :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  have half : solutionRate S / 2 ≤ (attempt S a).pr (IsRelation a) := by linarith [solutionRate_le S hK a, not_lt.1 good]
  linarith [mul_le_mul_of_nonneg_left half (Nat.cast_nonneg T)]

end Pools

/-- **Lemma 5.3.** A circuit of size `B poly(m)` that finds short solutions with probability `B ^ (-18)` gives a solver of
size `B ^ 19 poly(m)` that almost always succeeds, on a list of at most `5 m³` numbers. -/
theorem pools (a : ℕ) : ∃ c : ℕ, ∀ (P : Parameters) (B : ℕ) (q : Modulus P.m)
    (S : (P.Index → ZMod q) × ZMod q → Law (P.Index → Coeff P.k)), P.InRange B → HasQuantumCirc S (B * P.m ^ a) →
    1 / (B : ℝ) ^ 18 ≤ solutionRate S →
      ∃ M, 2 ≤ M ∧ M ≤ 5 * P.m ^ 3 ∧ HasSolver q M P.k ((P.m ^ 2 + 1) / 2 ^ P.m) (B ^ 19 * P.m ^ c) := by
  apply Exists.intro
  intro P B q S range size often
  have B_pos := range.pos
  have two := P.two_le_m
  have hq := q.lt.le
  have few : Fintype.card P.Index + 1 ≤ P.m ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, sq]
    exact Nat.mul_lt_mul_of_pos_right (by have := P.two_mul_w_le; omega) (by omega)
  obtain ⟨σ, fails⟩ := Pools.exists_subsets (T := 2 * P.m * B ^ 18) S P.k_pos hq
    (le_trans (by exact_mod_cast range.negligible 4 18) often)
    (le_trans (le_of_eq (by push_cast; field_simp)) (mul_le_mul_of_nonneg_left often (Nat.cast_nonneg _)))
  refine ⟨(Fintype.card P.Index + 1) * (5 * P.m), le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),
    (Nat.mul_le_mul_right _ few).trans (le_of_eq (by ring)),
    (hasSolver_iff (by rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin])).2
      ⟨Pools.solver S σ, ?_, fails.trans ?_⟩⟩
  · apply Shared.Quantum.HasQCirc.mono
    · apply hasQuantumCirc_withCalls size
      · simp only [Pools.question, Pools.subsetSum]
        circuit []
      · apply hasCirc_firstSuccess
        · simp only [IsRelation, combination, Pools.spread]
          circuit []
        · unfold Pools.spread
          circuit []
    · polynomial [P.w_le, P.k_le, len_zmod_le hq, Coeff.len_le P.k]
  · rw [← add_div, add_comm]
    exact div_le_div_of_nonneg_right (add_le_add (by exact_mod_cast few) le_rfl) (by positivity)

end NumberPartitioning
