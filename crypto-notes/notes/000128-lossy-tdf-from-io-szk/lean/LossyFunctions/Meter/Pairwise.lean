import LossyFunctions.Hybrids.Pseudorandom

/-!
# A pseudorandom function is pairwise independent

Its values at any two points are independent, up to an error so small that it can be added up over all pairs. So second
moments over the whole table are those of a random function.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

variable [Regime] [Attackers] {u s t : Scale} {K X Y : Index → Type} [∀ i, Bits (K i)] [∀ i, Bits (X i)]
  [∀ i, Bits (Y i)] [∀ i, Data (K i)] [∀ i, Coins (Y i)] [∀ i, DecidableEq (X i)] {f : ∀ i, K i → X i → Y i}

namespace IsPRF

/-- One value looks uniform. -/
theorem ex_one (hf : IsPRF s t f) {φ : ∀ i, Y i → ℝ} (hφ : Estimable t φ) (x : ∀ i, X i) :
    (fun i => (unif (K i)).ex fun k => φ i (f i k (x i))) ~[s] fun i => (unif (Y i)).ex (φ i) :=
  (hf.resample (fun i g => φ i (g (x i))) (fun g _ => hφ.comp (fun i k => g i k (x i)) (by small)) x).congr
    (fun _ => rfl) (by simp)

theorem pr_one (hf : IsPRF s t f) {E : ∀ i, Y i → Prop} (hE : Small ⊤ E) (x : ∀ i, X i) :
    (fun i => (unif (K i)).pr fun k => E i (f i k (x i))) ~[s] fun i => (unif (Y i)).pr (E i) :=
  hf.ex_one (.indicator (dec := fun _ _ => Classical.propDecidable _) hE) x

/-- Two values look independent. -/
theorem pr_two (hf : IsPRF s t f) {E : ∀ i, Y i → Y i → Prop} (hE : Small₂ ⊤ E) {x x' : ∀ i, X i}
    (ne : ∀* i, x i ≠ x' i) :
    (fun i => (unif (K i)).pr fun k => E i (f i k (x i)) (f i k (x' i))) ~[s]
      fun i => (unif (Y i)).ex fun y => (unif (Y i)).pr (E i y) := by
  classical
  have test : Estimable t fun i (p : Y i × Y i) => if E i p.1 p.2 then (1 : ℝ) else 0 := .indicator hE
  have second := hf.resample (fun i g => if E i (g (x i)) (g (x' i)) then 1 else 0)
    (fun g _ => test.comp (fun i k => (g i k (x i), g i k (x' i))) (by small)) x'
  refine (second.trans (.of_eventuallyEq (ne.mono fun i ne => ?_))).trans
    (hf.ex_one (Estimable.average (φ := fun i y y' => if E i y y' then 1 else 0) test) x)
  simp [ne]

open Classical in
/-- The indicator of an event, less its mean. -/
def centered {α : Type} [Finite α] [Nonempty α] (E : α → Prop) (a : α) : ℝ := (if E a then 1 else 0) - (unif α).pr E

omit [Regime] [Attackers] in
theorem abs_centered_le {α : Type} [Finite α] [Nonempty α] (E : α → Prop) (a : α) : |centered E a| ≤ 1 := by
  have := (unif α).pr_nonneg E
  have := (unif α).pr_le_one E
  rw [centered]
  split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩

variable {E : ∀ i, X i → Y i → Prop}

theorem uncorrelated (hf : IsPRF s t f) (hE : Small₂ ⊤ E) {x x' : ∀ i, X i} (ne : ∀* i, x i ≠ x' i) :
    (fun i => (unif (K i)).ex fun k => centered (E i (x i)) (f i k (x i)) * centered (E i (x' i)) (f i k (x' i))) ~[s]
      fun _ => 0 := by
  classical
  have one (x x' : ∀ i, X i) := (hf.pr_one (E := fun i => E i (x i)) (by small) x).mul
    (c := fun i => (unif (Y i)).pr (E i (x' i))) (.const 1)
    (.of_forall fun _ => by simpa [abs_of_nonneg (Law.pr_nonneg _ _)] using Law.pr_le_one _ _)
  have two := hf.pr_two (E := fun i y y' => E i (x i) y ∧ E i (x' i) y') (by small) ne
  refine ((two.sub (one x x')).sub (one x' x)).of_sub_eq (.of_forall fun i => ?_)
  have both := (Law.pr_prod _ _ _).symm.trans ((unif (Y i)).pr_prod_and (unif (Y i)) (E i (x i)) (E i (x' i)))
  have expand (ν : Law (K i)) (p q : K i → Prop) (c c' : ℝ) :
      (ν.ex fun a => ((if p a then 1 else 0) - c) * ((if q a then 1 else 0) - c')) =
        (ν.pr fun a => p a ∧ q a) - c' * ν.pr p - c * ν.pr q + c * c' := by
    rw [← ν.ex_const (c * c')]
    simp only [Law.pr, ← Law.ex_const_mul, ← Law.ex_sub, ← Law.ex_add]
    exact ν.ex_congr fun a => by by_cases hp : p a <;> by_cases hq : q a <;> simp [hp, hq] <;> ring
  simp only [centered, expand]
  linarith

/-- A weighted count of pseudorandom events has a small variance, if every term has a small share. -/
theorem variance [∀ i, Data (X i)] [∀ i, Fintype (X i)] (hf : IsPRF s t f) (us : u ≪ s) (hX : Short s X)
    (hE : Small₂ ⊤ E) {μ : ∀ i, X i → ℝ} (share : ∀* i, ∀ x, 0 ≤ μ i x ∧ μ i x ≤ 1 / 2 ^ s i)
    (total : ∀* i, ∑ x, μ i x ≤ 1) :
    (fun i => (unif (K i)).ex fun k => (∑ x, μ i x * centered (E i x) (f i k x)) ^ 2) ~[u] fun _ => 0 := by
  let cov (i) (x x' : X i) := (unif (K i)).ex fun k => centered (E i x) (f i k x) * centered (E i x') (f i k x')
  have diagonal : (fun i => ∑ x, ∑ x', μ i x * (μ i x' * cov i x x')) ~[s]
      fun i => ∑ x, ∑ x', μ i x * (μ i x' * if x = x' then cov i x x' else 0) := by
    have le (x : ∀ i, X i) : ∀* i, |μ i (x i)| ≤ (1 : ℕ) := share.mono fun i h => by
      rw [abs_of_nonneg (h _).1, Nat.cast_one]
      exact (h _).2.trans (div_le_self zero_le_one (one_le_pow₀ one_le_two))
    refine .sum hX.card fun x _ => .sum hX.card fun x' _ => .mul (.mul ?_ (.const 1) (le x')) (.const 1) (le x)
    rcases large.em fun i => x i = x' i with eq | ne
    · exact .of_eventuallyEq (eq.mono fun _ eq => (ite_eq_left eq).symm)
    · exact (hf.uncorrelated hE ne).trans (.of_eventuallyEq (ne.mono fun _ ne => (ite_eq_right ne).symm))
  refine ((diagonal.mono us.le).trans (.of_le_inv_two_pow us (.const 1) ?_)).congr (fun i => ?_) fun _ => rfl
  · filter_upwards [share, total] with i share total
    have each (x) : |μ i x * (μ i x * cov i x x)| ≤ μ i x * (1 / 2 ^ s i * 1) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (share x).1]
      refine mul_le_mul_of_nonneg_left
        (mul_le_mul (share x).2 (Law.abs_ex_le_const _ fun k => ?_) (abs_nonneg _) (by positivity)) (share x).1
      rw [abs_mul]
      exact mul_le_one₀ (abs_centered_le _ _) (abs_nonneg _) (abs_centered_le _ _)
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_zero, Nat.cast_one]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => each x).trans ?_)
    rw [← Finset.sum_mul, mul_one]
    exact mul_le_of_le_one_left (by positivity) total
  · simp only [cov, ← Law.ex_const_mul, ← Law.ex_sum, sq, Finset.sum_mul_sum]
    exact Law.ex_congr _ fun k => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ring

end IsPRF

end LossyFunctions
