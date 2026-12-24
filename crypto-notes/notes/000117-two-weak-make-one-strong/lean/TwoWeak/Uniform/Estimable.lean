import TwoWeak.Uniform.Distinguishers
import Shared.LinearAlgebra.Estimates

/-!
# Functions that a uniform algorithm can estimate

A function into `[0, 1]` is *estimable* if it is an acceptance probability to within any inverse polynomial. Because the oracles
have no state, an algorithm can be run again and again, and so the estimable functions are closed under arithmetic. This is the
uniform counterpart of Lemma 8.5.
-/

noncomputable section
namespace TwoWeak.Uniform
open Complexity Cryptography Programs Set
variable {α Name : Type} [Coded Name] {X : α → Type} [∀ a, Coded (X a)]

/-- For every polynomial `k`, a quantum polynomial-time algorithm accepts with probability within `1 / k` of `f`. -/
structure Estimable (e : α → Tree) (E : α → Env Name) (f : α → ℝ) : Prop where
  mem : ∀ a, f a ∈ Icc 0 1
  estimate : ∀ k, PBound e k → ∃ verdict : α → Law Bool, QSample e E verdict ∧ ∀ a, k a * |chance (verdict a) - f a| ≤ 1

variable {e : α → Tree} {E : α → Env Name} {f f' : α → ℝ}

theorem Accepts.estimable : Accepts e E f → Estimable e E f
  | ⟨verdict, runs, eq⟩ => ⟨fun a => eq a ▸ chance_mem _, fun _ _ => ⟨verdict, runs, fun a => by simp [eq]⟩⟩

/-- In `[0, 1]`, the errors of factors add up. -/
theorem abs_mul_sub_mul_le {x x' y y' : ℝ} (hx' : x' ∈ Icc 0 1) (hy : y ∈ Icc 0 1) : |x * x' - y * y'| ≤ |x - y| + |x' - y'| := by
  rw [show x * x' - y * y' = x' * (x - y) + y * (x' - y') by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;> exact mul_le_of_le_one_left (abs_nonneg _) (by grind)

namespace Estimable

/-- Negate the verdict. -/
theorem one_sub (h : Estimable e E f) : Estimable e E fun a => 1 - f a := by
  refine ⟨fun a => Icc.one_sub_mem (h.mem a), fun k hk => ?_⟩
  obtain ⟨verdict, runs, near⟩ := h.estimate k hk
  refine ⟨_, runs.map (fun _ b => !b) (by ptime), fun a => ?_⟩
  have negated : chance ((verdict a).map (!·)) = 1 - chance (verdict a) := by simp [chance, ← Law.pr_not]
  rw [negated, sub_sub_sub_cancel_left, abs_sub_comm]
  exact near a

/-- Accept if both algorithms accept. -/
protected theorem mul (h : Estimable e E f) (h' : Estimable e E f') : Estimable e E fun a => f a * f' a := by
  refine ⟨fun a => unitInterval.mul_mem (h.mem a) (h'.mem a), fun k hk => ?_⟩
  obtain ⟨verdict, runs, near⟩ := h.estimate _ (hk.mul (.const 2))
  obtain ⟨verdict', runs', near'⟩ := h'.estimate _ (hk.mul (.const 2))
  refine ⟨_, (runs.prod runs').map (fun _ b => b.1 && b.2) (by ptime), fun a => ?_⟩
  have both : chance (((verdict a).prod (verdict' a)).map fun b => b.1 && b.2) = chance (verdict a) * chance (verdict' a) := by
    simp only [chance, Law.pr_map, Bool.and_eq_true, ← Law.pr_prod_and]
  have errors := mul_le_mul_of_nonneg_left
    (abs_mul_sub_mul_le (x := chance (verdict a)) (y' := f' a) (chance_mem (verdict' a)) (h.mem a)) (k a).cast_nonneg
  push_cast at near near'
  rw [both]
  linarith [near a, near' a]

/-- Accept if `n` runs all accept. -/
protected theorem pow {n : α → ℕ} (h : Estimable e E f) (hn : PTime e n) : Estimable e E fun a => f a ^ n a := by
  refine ⟨fun a => ⟨pow_nonneg (h.mem a).1 _, pow_le_one₀ (h.mem a).1 (h.mem a).2⟩, fun k hk => ?_⟩
  obtain ⟨verdict, runs, near⟩ := h.estimate _ (hk.mul hn.pbound)
  refine ⟨_, (runs.iid (.fin hn)).map (fun _ b => decide (∀ i, b i = true)) (by ptime), fun a => ?_⟩
  have all : chance (((verdict a).iid (Fin (n a))).map fun b => decide (∀ i, b i = true)) = chance (verdict a) ^ n a := by
    simpa [chance] using Law.pr_pi_forall (fun _ : Fin (n a) => verdict a) fun _ b => b = true
  have small {x : ℝ} (hx : x ∈ Icc 0 1) : |x| ≤ 1 := (abs_of_nonneg hx.1).trans_le hx.2
  have errors := Real.abs_pow_sub_pow_le_mul (small (chance_mem (verdict a))) (small (h.mem a)) (n a)
  rw [all]
  exact (mul_le_mul_of_nonneg_left errors (k a).cast_nonneg).trans (by simpa [mul_assoc] using near a)

variable [Finite Name]

/-- Draw the parameter, and run the algorithm for it. -/
protected theorem ex {μ : ∀ a, Law (X a)} {f : (Σ a, X a) → ℝ} (drawn : PSample e μ)
    (h : Estimable (ext e X) (fun x => E x.1) f) : Estimable e E fun a => (μ a).ex fun x => f ⟨a, x⟩ := by
  refine ⟨fun a => ⟨Law.ex_nonneg _ _ fun _ => (h.mem _).1, Law.ex_le_const _ fun _ => (h.mem _).2⟩, fun k hk => ?_⟩
  obtain ⟨verdict, runs, near⟩ := h.estimate _ (hk.pull Sigma.fst ptree_ext)
  refine ⟨_, runs.bind (Y := fun _ => Bool) drawn, fun a => ?_⟩
  refine (mul_le_mul_of_nonneg_left ((μ a).abs_ex_sub_le (φ := fun x => chance (verdict ⟨a, x⟩)) fun _ => le_rfl)
    (k a).cast_nonneg).trans ?_
  rw [← Law.ex_const_mul]
  exact Law.ex_le_const _ fun x => near ⟨a, x⟩

/-- Run both algorithms many times, and accept if a random threshold separates the two counts. -/
protected theorem abs_sub (h : Estimable e E f) (h' : Estimable e E f') : Estimable e E fun a => |f a - f' a| := by
  refine ⟨fun a => by have := h.mem a; have := h'.mem a; grind, fun k hk => ?_⟩
  obtain ⟨verdict, runs, near⟩ := h.estimate _ (hk.mul (.const 3))
  obtain ⟨verdict', runs', near'⟩ := h'.estimate _ (hk.mul (.const 3))
  obtain ⟨L, hL, many, threshold⟩ := exists_psample_range ((hk.mul (.const 3)).pow 2)
  have count {verdict : α → Law Bool} (runs : QSample e E verdict) : QSample e E fun a => heads (L a + 1) (verdict a) :=
    (runs.iid (κ := fun a => Fin (L a + 1)) (by ptime)).map _ (by ptime)
  have separated := (((count runs).prod (count runs')).pull (e' := ext e fun a => Fin (L a + 1)) Sigma.fst ptree_ext).map
    (fun x c => decide ¬(x.2.val < c.1 ↔ x.2.val < c.2)) (by ptime)
  refine ⟨fun a => gap (L a) (verdict a) (verdict' a), separated.bind (Y := fun _ => Bool) (E := E) threshold, fun a => ?_⟩
  have sampling : k a * 3 * (1 / √(L a + 1 : ℕ)) ≤ 1 := by
    rw [mul_one_div]
    exact div_le_one_of_le₀ (Real.le_sqrt_of_sq_le (mod_cast (many a).trans (Nat.le_succ _))) (Real.sqrt_nonneg _)
  push_cast at near near'
  exact (mul_le_mul_of_nonneg_left (abs_chance_gap_sub_le ..) (k a).cast_nonneg).trans (by linarith [near a, near' a])

end Estimable

end TwoWeak.Uniform
