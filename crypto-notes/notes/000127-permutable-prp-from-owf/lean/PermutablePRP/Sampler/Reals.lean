import Shared.Complexity.PolyTime.Binary.Int
import Shared.Cryptography.OneWay.Losses
import Shared.LinearAlgebra.Taylor

/-! # Real numbers that can be computed to any number of places in polynomial time -/

noncomputable section
namespace PermutablePRP.Sampling
open Complexity Finset
open scoped Nat

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {x y : α → ℝ} {q : α → ℚ} {n : α → ℕ}

/-- Given the code `e a` and `k` in unary, a fraction within `2 ^ -k` of `x a` can be computed in polynomial time. -/
def Approximable (e : α → Tree) (x : α → ℝ) : Prop :=
  ∃ q : (Σ _ : α, ℕ) → ℚ, BTime (ext e fun _ => ℕ) q ∧ ∀ p, |q p - x p.1| ≤ 1 / 2 ^ p.2

namespace Approximable

theorem congr (h : Approximable e x) (eq : ∀ a, y a = x a) : Approximable e y := (funext eq : y = x) ▸ h

theorem pull (h : Approximable e x) (f : α' → α) (hf : PTree e' fun a => e (f a)) : Approximable e' fun a => x (f a) :=
  let ⟨q, hq, near⟩ := h
  ⟨fun p => q ⟨f p.1, p.2⟩, hq.pull _ (hf.ext_map fun _ => ℕ), fun p => near ⟨f p.1, p.2⟩⟩

theorem rat (hq : BTime e q) : Approximable e fun a => q a :=
  ⟨fun p => q p.1, PTime.weaken hq, fun _ => by rw [sub_self, abs_zero]; positivity⟩

/-- The approximation with `n` places. -/
theorem exists_rat (h : Approximable e x) (hn : PTime e n) : ∃ q : α → ℚ, BTime e q ∧ ∀ a, |q a - x a| ≤ 1 / 2 ^ n a :=
  let ⟨q, hq, near⟩ := h
  ⟨fun a => q ⟨a, n a⟩, PTime.pull hq _ hn.ptree_ext, fun a => near ⟨a, n a⟩⟩

/-- An error of `n · 2 ^ -k` is as good as one of `2 ^ -k`, even if `n` is written in binary. -/
theorem of_limit {y : (Σ _ : α, ℕ) → ℝ} (hy : Approximable (ext e fun _ => ℕ) y) (hn : BTime e n)
    (near : ∀ p, |y p - x p.1| ≤ n p.1 * (1 / 2 ^ p.2)) : Approximable e x := by
  obtain ⟨l, hl, lt⟩ := hn.exists_length
  obtain ⟨q, hq, close⟩ := (hy.pull (e' := ext e fun _ => ℕ) (fun p => ⟨p.1, p.2 + 1 + l p.1⟩)
    (ptree_ext.node ((PTime.var.addNat (.const 1)).addNat hl.weaken))).exists_rat (n := fun p => p.2 + 1) (by ptime)
  refine ⟨q, hq, fun p => (abs_sub_le _ _ _).trans ((add_le_add (close p) (near _)).trans ?_)⟩
  calc _ ≤ 1 / 2 ^ (p.2 + 1) + 2 ^ l p.1 * (1 / 2 ^ (p.2 + 1 + l p.1) : ℝ) := by gcongr; exact_mod_cast (lt p.1).le
    _ = _ := by field_simp; ring

theorem add (hx : Approximable e x) (hy : Approximable e y) : Approximable e fun a => x a + y a := by
  obtain ⟨q, hq, near⟩ := hx
  obtain ⟨r, hr, near'⟩ := hy
  refine of_limit (rat (hq.addRat hr)) (BTime.const 2) fun p => ?_
  push_cast
  rw [add_sub_add_comm]
  linarith [abs_add_le (q p - x p.1) (r p - y p.1), near p, near' p]

theorem rat_mul (hq : BTime e q) (hx : Approximable e x) : Approximable e fun a => q a * x a := by
  obtain ⟨r, hr, near⟩ := hx
  refine of_limit (rat (BTime.mulRat (PTime.weaken hq) hr)) hq.absRat.ceilRat.toNat fun p => ?_
  rw [Rat.cast_mul, ← mul_sub, abs_mul]
  have : |q p.1| ≤ (⌈|q p.1|⌉.toNat : ℕ) := (Int.le_ceil _).trans (by exact_mod_cast Int.self_le_toNat _)
  exact mul_le_mul (by exact_mod_cast this) (near p) (abs_nonneg _) (Nat.cast_nonneg _)

theorem neg (hx : Approximable e x) : Approximable e fun a => -x a :=
  (rat_mul (BTime.const (-1)) hx).congr fun _ => by simp

theorem sub (hx : Approximable e x) (hy : Approximable e y) : Approximable e fun a => x a - y a :=
  (hx.add hy.neg).congr fun _ => sub_eq_add_neg ..

theorem sum {y : α → ℕ → ℝ} (hn : PTime e n) (hy : Approximable (ext e fun _ => ℕ) fun p => y p.1 p.2) :
    Approximable e fun a => ∑ i ∈ range (n a), y a i := by
  obtain ⟨q, hq, near⟩ := (hy.pull (e' := ext (ext e fun _ => ℕ) fun _ => ℕ) (fun p => ⟨p.1.1, p.2⟩)
    (ptree_ext.ext_map fun _ => ℕ)).exists_rat (n := fun p => p.1.2) PTime.var.weaken
  refine of_limit (rat (BTime.sumRat (f := fun p i => q ⟨p, i⟩) hn.weaken.finsetRange hq)) hn.btime fun p => ?_
  rw [Rat.cast_sum, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => near ⟨p, i⟩).trans_eq (by simp))

theorem ite {c : α → Prop} [DecidablePred c] (hc : PDec e c) (hx : Approximable e x) :
    Approximable e fun a => if c a then x a else 0 :=
  (rat_mul (q := fun a => if c a then 1 else 0) (by polytime) hx).congr fun _ => by split_ifs <;> simp

/-! ## The exponential function -/

/-- Between `-n` and `0`, the first `k` terms of the exponential series are within `9 ^ n · 2 ^ -k` of its sum. -/
theorem exp_rat (hq : BTime e q) (hn : PTime e n) (range : ∀ a, (q a : ℝ) ∈ Set.Icc (-(n a : ℝ)) 0) :
    Approximable e fun a => Real.exp (q a) := by
  refine of_limit (n := fun a => 3 ^ (2 * n a))
    (rat (q := fun p => ∑ i ∈ Finset.range p.2, 1 / (i ! : ℕ) * q p.1 ^ i) (by polytime)) (by polytime) ?_
  rintro ⟨a, k⟩
  have taylor := abs_sub_taylor_le (a := 0) (x := q a) (M := 1) (fun _ => Real.exp) k (fun _ _ t _ => Real.hasDerivAt_exp t)
    fun t ht => by rw [abs_of_pos (Real.exp_pos t), Real.exp_le_one_iff]; exact ht.2.trans (max_le le_rfl (range a).2)
  have term : (2 * |(q a : ℝ)|) ^ k / k ! ≤ 3 ^ (2 * n a) :=
    calc _ ≤ Real.exp (2 * |(q a : ℝ)|) := Real.pow_div_factorial_le_exp _ (by positivity) k
      _ ≤ Real.exp 1 ^ (2 * n a) := by
          rw [← Real.exp_nat_mul, Real.exp_le_exp, abs_of_nonpos (range a).2]
          push_cast
          linarith [(range a).1]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _
  simp only [Real.exp_zero, sub_zero] at taylor
  push_cast
  rw [abs_sub_comm]
  exact taylor.trans (le_trans (le_of_eq (by rw [mul_pow]; field_simp)) (mul_le_mul_of_nonneg_right term (by positivity)))

/-- To the left of `0` the exponential function is 1-Lipschitz, and to the left of `-k` it is below `2 ^ -k`. -/
theorem exp (hx : Approximable e x) (nonpos : ∀ a, x a ≤ 0) : Approximable e fun a => Real.exp (x a) := by
  obtain ⟨q, hq, near⟩ := hx
  refine of_limit (exp_rat (q := fun p => max (-(p.2 : ℚ)) (min (q p) 0)) (by polytime) PTime.var fun p => by simp)
    (BTime.const 2) fun p => ?_
  push_cast
  have lipschitz := abs_sub_le_mul_of_hasDerivAt (s := Set.Iic 0) (C := 1) (x := max (-(p.2 : ℝ)) (x p.1))
    (y := max (-(p.2 : ℝ)) (min (q p : ℝ) 0)) (fun t _ => Real.hasDerivAt_exp t)
    (fun t ht => by rwa [abs_of_pos (Real.exp_pos t), Real.exp_le_one_iff]) (by simp [nonpos]) (by simp)
  have clamped : |max (-(p.2 : ℝ)) (min (q p : ℝ) 0) - max (-(p.2 : ℝ)) (x p.1)| ≤ 1 / 2 ^ p.2 := by
    refine (abs_max_sub_max_le_max ..).trans (le_trans ?_ (near p))
    simpa [nonpos] using abs_min_sub_min_le_max (q p : ℝ) 0 (x p.1) 0
  have tail : |Real.exp (max (-(p.2 : ℝ)) (x p.1)) - Real.exp (x p.1)| ≤ 1 / 2 ^ p.2 := by
    rcases le_total (-(p.2 : ℝ)) (x p.1) with le | le
    · rw [max_eq_right le, sub_self, abs_zero]
      positivity
    · rw [max_eq_left le, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 le))]
      linarith [Real.exp_pos (x p.1), Cryptography.exp_neg_le_one_div_two_pow (le_refl (p.2 : ℝ))]
  exact (abs_sub_le _ (Real.exp (max (-(p.2 : ℝ)) (x p.1))) _).trans (by linarith)

end Approximable
end PermutablePRP.Sampling
