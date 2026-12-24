import LossyFunctions.Meter.Buses
import LossyFunctions.Hybrids.Errors
import LossyFunctions.Hybrids.Tactic

/-!
# Two ways to draw a weighted probability

Equations (9.1) and (9.2) together. Let `a` be between `N / 4` and `N`. Then `N` times the wait for the first of `m`
buses is distributed like `a` times the wait for the first of `j`, where `j` is binomial. The errors come from rounding
the times, and from the chance that `j` is 0.
-/

noncomputable section
namespace LossyFunctions.Meter
open Filter Regime

variable [Regime] {n m : Scale} {a N B : Index → ℕ}

theorem thinning (nm : n ≪ m) (h : Index → ℕ → ℝ) (hB : Poly ⊤ B) (bound : ∀* i, ∀ x, |h i x| ≤ B i)
    (ha : ∀* i, a i ≤ N i ∧ N i ≤ 4 * a i)
    (slowly : ∀ x x' : Index → ℕ, (∀* i, x i ≤ x' i ∧ x' i ≤ x i + N i ∧ x' i ≤ N i * 2 ^ m i) →
      (fun i => h i (x i)) ~[n] fun i => h i (x' i)) :
    (fun i => (firstBus (2 ^ m i) (m i)).ex fun x => h i (N i * x)) ~[n]
      fun i => (binomial (m i) (a i / N i)).ex fun j => (firstBus (2 ^ m i) j).ex fun x => h i (a i * x) := by
  rcases large.em fun i => 0 < a i with pos | zero
  swap
  · exact .of_eventuallyEq ((zero.and ha).mono fun i _ => by simp [show a i = 0 by omega, show N i = 0 by omega])
  -- A multiple of the wait is, up to rounding, a wait measured in a finer unit.
  have finer (c j : Index → ℕ) (hc : ∀* i, 0 < c i ∧ c i ≤ N i) :
      (fun i => (firstBus (2 ^ m i) (j i)).ex fun x => h i (c i * x)) ~[n]
        fun i => (firstBus (c i * 2 ^ m i) (j i)).ex (h i) := by
    refine .trans (.of_eventuallyEq (hc.mono fun i hc => (firstBus_div hc.1 (Nat.two_pow_pos _) _ _).symm))
      (.ex_support _ fun x hx => slowly _ _ (hc.mono fun i hc => ⟨Nat.mul_div_le _ _, ?_, ?_⟩))
    · have := Nat.div_add_mod (x i) (c i)
      have := Nat.mod_lt (x i) hc.1
      omega
    · exact (le_of_mem_firstBus (hx i)).trans (Nat.mul_le_mul_right _ hc.2)
  have ratio (i) : ((a i * 2 ^ m i : ℕ) / (N i * 2 ^ m i : ℕ) : ℝ) = a i / N i := by
    push_cast
    exact mul_div_mul_right _ _ (by positivity)
  have late : (fun i => (firstBus (N i * 2 ^ m i) (m i)).pr (a i * 2 ^ m i ≤ ·)) ~[n] fun _ => 0 := by
    obtain ⟨t, nt, tm⟩ := nm.exists_between
    refine .of_le_inv_two_pow nt (.const 1) ?_
    filter_upwards [pos, ha, Poly.le (f := fun i => 4 * t i) (by small) tm] with i pos ha many
    have hN : (0 : ℝ) < N i := Nat.cast_pos.2 (by omega)
    rw [sub_zero, abs_of_nonneg (Law.pr_nonneg _ _), Nat.cast_one,
      pr_le_firstBus (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) (Nat.mul_le_mul_right _ ha.1), ratio]
    refine pow_le_inv_two_pow ((div_le_one hN).2 (Nat.cast_le.2 ha.1)) ?_ many
    rw [← mul_div_assoc, one_le_div hN]
    exact_mod_cast ha.2
  calc _ ~[n] fun i => (firstBus (N i * 2 ^ m i) (m i)).ex (h i) := finer N m ((pos.and ha).mono fun _ _ => by omega)
    _ ~[n] fun i => (firstBus (N i * 2 ^ m i) (m i)).ex fun x => h i (min x (a i * 2 ^ m i)) :=
      .ex_unless _ _ late (m := fun i => B i + B i) (by small)
        (bound.mono fun i bound x => by push_cast; exact (abs_sub _ _).trans (add_le_add (bound _) (bound _)))
        fun x _ early => .of_eventuallyEq (early.mono fun i early => congrArg _ (by omega))
    _ ~[n] fun i => (binomial (m i) (a i / N i)).ex fun j => (firstBus (a i * 2 ^ m i) j).ex (h i) :=
      .of_eventuallyEq ((pos.and ha).mono fun i ha => by
        rw [firstBus_min (Nat.mul_pos ha.1 (Nat.two_pow_pos _)) (Nat.mul_le_mul_right _ ha.2.1), ratio])
    _ ~[n] _ := .ex _ fun j => (finer a j ((pos.and ha).mono fun _ _ => by omega)).symm

end LossyFunctions.Meter
