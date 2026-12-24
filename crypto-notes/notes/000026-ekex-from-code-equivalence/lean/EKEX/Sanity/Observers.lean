import EKEX.Quantum.Basic
import EKEX.Masks.Shuffles
import EKEX.Geometry.Containment
import EKEX.Cost

/-! # The observers see what a small circuit sees

So the facts of `EKEX.Hiding` have content: a mask that leaves every coordinate in place hides nothing. -/

noncomputable section
namespace EKEX
open Complexity

/-- The sign that a Boolean circuit computes is the bias of an observer. -/
theorem bias_of_circuit (G : GateSet) {α : Type} [Bits α] {f : α → Bool} {s : ℕ} (h : HasCirc f s) (short : len α + 1 ≤ s) :
    (observers G).Bias (fun x => weight (some (f x))) (2 ^ 12 * s) :=
  ⟨fun _ => abs_weight_le_one _, _, quantum_of_circuit h (by rwa [len_bool]),
    (Law.pr_eq_zero _ fun H bad => bad fun x => by simp only [Law.ex_pure, sub_self, abs_zero]; positivity).trans_le (by positivity)⟩

/-- With all coordinates marked, an observer of 2⁸⁰ gates recognises the relayed code. -/
theorem unmasked_code_is_recognised (G : GateSet) {N h : ℕ} (long : 130 ≤ N) (short : N ≤ 2 ^ 14) (two : 2 ≤ h) (half : 2 * h ≤ N) :
    ¬(observers G).HidesOrigin 37 (2 ^ 80) 0.5 0.5 N h N := by
  classical
  intro hides
  have size : Fintype.card (Fin N) ≤ 2 ^ 14 := by simpa using short
  have even : 2 * h ≤ Fintype.card (Fin N) := by simpa using half
  have equal : HasCirc (fun x : Code 37 (Fin N) × Code 37 (Fin N) => decide (x.1 ≤ x.2)) (2 ^ 62) := by circuit
  have length : len (Code 37 (Fin N) × Code 37 (Fin N)) ≤ 2 ^ 40 := by circuit
  have seen := (observers G).mono (bias_of_circuit G equal (by omega)) (show _ ≤ (2 : ℝ) ^ 80 by norm_num)
  have bound := hides (Fin N) Finset.univ (by simp) (by simp) _ 1 seen fun x y => by
    linarith [abs_le.1 (abs_weight_le_one (some (decide (x.1 ≤ x.2)))), abs_le.1 (abs_weight_le_one (some (decide (y.1 ≤ y.2))))]
  rw [Law.ex_bind, Law.ex_prod] at bound
  have real : ((randomCode 37 (Fin N) h).ex fun U => ((shuffle Finset.univ).map fun π : Equiv.Perm (Fin N) => (U, U.restrict π)).ex
      fun x => weight (some (decide (x.1 ≤ x.2)))) ≤ -1 := by
    refine Law.ex_le_const _ fun U => ?_
    rw [Law.ex_map]
    refine Law.ex_le_const_support _ fun π mem => ?_
    obtain rfl : π = 1 := Equiv.ext fun i => (Geometry.mem_support_uniformOn ⟨1, fun _ _ => rfl⟩).1 mem i (Finset.mem_univ i)
    rw [Masks.restrict_one, decide_eq_true le_rfl]; exact le_rfl
  have ideal : 0.5 ≤ (randomCode 37 (Fin N) h).ex fun U => (randomCode 37 (Fin N) h).ex fun V => weight (some (decide (U ≤ V))) := by
    refine Law.const_le_ex_support _ fun U mem => ?_
    have dim := ((Geometry.mem_support_randomCode even).1 mem).2
    obtain ⟨v, hv, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := U) (by rintro rfl; simp [LinearCode.dim] at dim; omega)
    have small : ((37 : ℕ) : ℝ) / ((37 : ℕ) : ℝ) ^ h ≤ ((37 : ℕ) : ℝ) / ((37 : ℕ) : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_right₀ (by norm_num) two)
    have rare : ((randomCode 37 (Fin N) h).pr fun V => U ≤ V) ≤ 0.1 :=
      (Law.pr_mono_support _ fun V m le => ((Geometry.mem_support_randomCode even).1 m).1 (le hv)).trans
        ((Geometry.pr_mem_dual_randomCode even (by simpa using long) ne).trans
          ((mul_le_mul_of_nonneg_left small (by norm_num)).trans (by norm_num)))
    rw [Law.ex_congr _ (ψ := fun V => if U ≤ V then -1 else 1) fun V => by by_cases le : U ≤ V <;> simp [le, weight], Law.ex_ite]
    linarith
  linarith [(abs_le.1 bound).1]

end EKEX
