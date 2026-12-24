import Shared.Complexity.Circuit.Boolean
import Shared.Probability.Sampling

/-! # Rejection sampling by a circuit

The first of `B` independent samples that passes a test has almost the conditional law, and a small circuit selects it. -/

noncomputable section
namespace Cryptography
open Complexity

variable {α : Type} {B s : ℕ}

open Classical in
/-- The first entry of `x` that satisfies `E`, or `fallback` if there is none. -/
def firstPassing (E : α → Prop) (fallback : α) (x : Fin B → α) : α := ((List.ofFn x).find? (E ·)).getD fallback

theorem firstPassing_succ (E : α → Prop) [DecidablePred E] (fallback : α) (x : Fin (B + 1) → α) :
    firstPassing E fallback x = if E (x 0) then x 0 else firstPassing E fallback fun i => x i.succ := by
  by_cases h : E (x 0) <;> simp [firstPassing, List.ofFn_succ, h]

/-- If one sample in `Q` passes, then `Q * T` samples are enough except with probability `2 ^ -T`. -/
theorem close_firstPassing (μ : Law α) {E : α → Prop} (fallback : α) {Q T : ℕ} (often : 1 ≤ Q * μ.pr E)
    (enough : Q * T ≤ B) : Close (1 / 2 ^ T) ((μ.iid (Fin B)).map (firstPassing E fallback)) (μ.cond E) := by
  classical
  refine (μ.close_iid_find? E B fallback).mono ?_
  have nonneg : 0 ≤ 1 - μ.pr E := sub_nonneg.2 (μ.pr_le_one E)
  have bernoulli (n : ℕ) : (1 - μ.pr E) ^ n * (1 + n * μ.pr E) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have : 0 ≤ (1 - μ.pr E) ^ n * ((n + 1) * μ.pr E ^ 2) := by positivity
      rw [pow_succ, Nat.cast_succ]
      linarith
  have half : (1 - μ.pr E) ^ Q ≤ 1 / 2 := by
    linarith [bernoulli Q, mul_le_mul_of_nonneg_left often (pow_nonneg nonneg Q)]
  calc (1 - μ.pr E) ^ B ≤ (1 - μ.pr E) ^ (Q * T) := pow_le_pow_of_le_one nonneg (by linarith [μ.pr_nonneg E]) enough
    _ ≤ (1 / 2) ^ T := by rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg nonneg Q) half T
    _ = 1 / 2 ^ T := one_div_pow ..

variable [Bits α]

theorem hasCirc_firstPassing {E : α → Prop} [DecidablePred E] (test : HasCirc (fun a => if E a then (1 : F2) else 0) s)
    (fallback : α) (B : ℕ) : HasCirc (firstPassing E fallback (B := B)) (B * (s + 3 * len α)) := by
  induction B with
  | zero => exact (IsProj.const fallback).hasCirc.congr fun x => by simp [firstPassing]
  | succ B ih =>
    have head : IsProj fun x : Fin (B + 1) → α => x 0 := by fun_prop
    have tail : IsProj fun (x : Fin (B + 1) → α) (i : Fin B) => x i.succ := by fun_prop
    refine (((test.comp_proj head).ite (head.hasCirc (s := 0)) (ih.comp_proj tail)).mono (le_of_eq (by ring))).congr
      fun x => ?_
    rw [firstPassing_succ]
    by_cases h : E (x 0) <;> simp [h]

/-- Any test on a small type can be looked up in a table. -/
theorem hasCirc_firstPassing_table [Faithful α] [Fintype α] (E : α → Prop) (fallback : α) (B : ℕ) :
    HasCirc (firstPassing E fallback (B := B)) (B * (Fintype.card α * (len α + 2) + 3 * len α)) := by
  classical
  exact hasCirc_firstPassing ((HasCirc.table _).mono (by simp)) fallback B

end Cryptography
