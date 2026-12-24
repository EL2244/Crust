import OneHardCode.Rules.Near
import Shared.Probability.Concentration.Jensen

/-!
# Conditioning in a decision problem

A pseudorandom string may be recognizable once one knows something about its secret. That cannot happen if two samples with the
same secret are pseudorandom together. This is the paper's lemma on conditioning, without the hashing that provides the two samples.
-/

namespace OneHardCode.Near
open Complexity

variable {Ω V W : Type} [AddCommGroup V] [AddCommGroup W] {ε π : ℝ} {ρ : Law Ω} {f : Ω → Law V} {ν : Law V}
  (h : (ρ.bind fun ω => (f ω).prod (f ω)) ∼[ε] ν.prod ν)
include h

/-- Each circuit has a small advantage for most secrets. -/
theorem ex_abs_le {D : V → F2} {n : ℕ} (hD : Ands D n) :
    (ρ.ex fun ω => |((f ω).pr fun x => D x = 1) - ν.pr fun x => D x = 1|) ≤ (n + 1) * (2 * √ε) := by
  have hε := h.nonneg
  have once := h _ _ (hD.pre fun p : V × V => p.1)
  have twice := h _ _ ((hD.pre fun p : V × V => p.1).mul (hD.pre fun p : V × V => p.2))
  have first (μ : Law V) : ((μ.prod μ).pr fun x => D x.1 = 1) = μ.pr fun x => D x = 1 :=
    congrArg (·.pr fun x => D x = 1) (μ.prod_map_fst μ)
  have both (μ : Law V) := μ.pr_prod_and μ (fun x => D x = 1) fun x => D x = 1
  simp only [Law.pr_bind ρ, F2.mul_eq_one_iff, first, both] at once twice
  have c0 := ν.pr_nonneg fun x => D x = 1
  have c1 := ν.pr_le_one fun x => D x = 1
  generalize (ν.pr fun x => D x = 1) = c at *
  refine (ρ.ex_abs_le_sqrt_ex_sq _).trans ((Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity)))
  have square (a : ℝ) : (a - c) ^ 2 = a * a - 2 * c * a + c * c := by ring
  simp only [square, Law.ex_add, Law.ex_sub, Law.ex_const, ρ.ex_const_mul (2 * c), mul_pow, Real.sq_sqrt hε]
  have small : (0 : ℝ) ≤ (n + 1) * ε := by positivity
  have : (0 : ℝ) ≤ n * ((n + 1) * ε) := by positivity
  push_cast at twice
  linarith [(abs_le.1 twice).2, mul_le_mul_of_nonneg_left (abs_le.1 once).1 c0, mul_le_mul_of_nonneg_right c1 small]

/-- The secret may be conditioned on any event that is not too unlikely. -/
theorem given {E : Ω → Prop} (pos : 0 < π) (likely : π ≤ ρ.pr E) : (ρ.cond E).bind f ∼[2 * √ε / π] ν := fun n D hD => by
  classical
  rw [Law.pr_bind, ← (ρ.cond E).ex_const (ν.pr _), ← Law.ex_sub, ← mul_div_assoc]
  refine (Law.abs_ex_le _ _).trans ?_
  rw [Law.ex_cond (pos.trans_le likely)]
  refine div_le_div₀ (by positivity) ((ρ.ex_mono fun ω => ?_).trans (h.ex_abs_le hD)) pos likely
  split_ifs <;> simp

/-- A function of the secret with few values may be revealed. -/
theorem leak {ι : Type} [Fintype ι] (p : Ω → ι) (g : ι → V → W) (hg : ∀ i, Affine (g i) := by affine) :
    (ρ.bind fun ω => (f ω).map (g (p ω))) ∼[Fintype.card ι * (2 * √ε)] ρ.bind fun ω => ν.map (g (p ω)) := fun n D hD => by
  let gap (i ω) := |((f ω).pr fun x => D (g i x) = 1) - ν.pr fun x => D (g i x) = 1|
  rw [Law.pr_bind, Law.pr_bind]
  refine (ρ.abs_ex_sub_le (e := fun ω => ∑ i, gap i ω) fun ω =>
    Finset.single_le_sum (f := (gap · ω)) (fun _ _ => abs_nonneg _) (Finset.mem_univ (p ω))).trans ?_
  rw [Law.ex_sum]
  refine (Finset.sum_le_sum fun i _ => h.ex_abs_le (hD.pre _ (hg i))).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end OneHardCode.Near
