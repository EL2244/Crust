import LinearLength.Definitions
import Shared.Probability.Basic

/-! # Three facts about conditioning -/

noncomputable section

namespace LinearLength

variable {α β : Type}

theorem unif_cond_ne_zero (K : Type) [Field K] [Finite K] : (unif K).cond (· ≠ 0) = nonzero K :=
  have : Nonempty {a : K // a ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  (unif_cond_eq_law _).trans (law_equiv unitsEquivNeZero Subtype.val).symm

theorem prod_cond_right (μ : Law α) {ν : Law β} (P : β → Prop) (possible : 0 < ν.pr P) :
    (μ.prod ν).cond (P ·.2) = μ.prod (ν.cond P) := by
  simpa using μ.prod_cond (E := fun _ => True) (by simp) possible

/-- An outcome with the property `P` may be replaced by a fresh one with that property. -/
theorem bind_redraw (μ : Law α) (P : α → Prop) [DecidablePred P] (f : α → Law β) :
    μ.bind f = μ.bind fun a => if P a then (μ.cond P).bind f else f a := by
  ext φ
  have centered := μ.pr_mul_ex_cond P fun a => (f a).ex φ - ((μ.cond P).bind f).ex φ
  rw [Law.ex_sub, Law.ex_const, Law.ex_bind, sub_self, mul_zero] at centered
  rw [Law.ex_bind, Law.ex_bind, ← sub_eq_zero, ← Law.ex_sub]
  exact (μ.ex_congr fun a => by split_ifs <;> simp).trans centered.symm

end LinearLength
