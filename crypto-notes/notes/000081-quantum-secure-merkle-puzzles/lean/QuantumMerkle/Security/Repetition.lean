import QuantumMerkle.Quantum.Adversary
import QuantumMerkle.Security.Executions

/-!
# Running several copies of a protocol (Section 6)

Nothing here refers to the tree. Suppose that the execution of a protocol can be sampled with the transcript first, in such a
way that telling two values of Bob's key apart has an adversary matrix. Then the XOR of the keys of `t` copies is secure. This
is Lemma 6.3 together with the treatment of aborts in the proof of Theorem 6.1.
-/

noncomputable section
namespace QuantumMerkle.Protocol
open Complexity Cryptography Shared.Quantum
variable {X M₁ Mem M₂ Ω : Type} [Fintype X] {b t : ℕ} (P : Protocol X b M₁ Mem M₂)

/-- A sum of independent terms is uniform if one of them is. -/
theorem ex_sum_eq_ex_unif {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Finite G] (g : ι → G → G) (i : ι)
    (uniform : ∀ x, g i x = x) (φ : G → ℝ) : ((unif (ι → G)).ex fun x => φ (∑ j, g j (x j))) = (unif G).ex φ := by
  rw [unif_pi, Law.ex_pi_update _ i]
  refine (Law.ex_congr _ fun x => ?_).trans (Law.ex_const ..)
  rw [← ex_unif_comp (law_add_right (∑ j ∈ Finset.univ.erase i, g j (x j))) φ]
  refine Law.ex_congr _ fun y => congrArg φ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, uniform]
  exact congrArg _ (Finset.sum_congr rfl fun j mem => by rw [Function.update_of_ne (Finset.ne_of_mem_erase mem)])

/-- Let `f K challenge` be Eve's probability of accepting when the copies have the keys `K`. Fix the challenge at the XOR of
uniform strings, and let a hidden bit of each copy decide whether its key is shifted by a common uniform `Δ`. The challenge is
then Bob's key if the XOR of the bits is `0`, and independent of it otherwise. -/
theorem real_sub_random (pos : 0 < t) (f : (Fin t → Str b) → Str b → ℝ) :
    ((unif (Fin t → Str b)).ex fun K => f K (∑ j, K j) - (unif (Str b)).ex (f K)) =
      -(unif (Str b)).ex fun Δ => (unif (Fin t → Str b)).ex fun K => (unif (Fin t → F2)).ex fun c =>
        bitSign (∑ j, c j) * (1 - 2 * f (fun j => K j - c j • Δ) (∑ j, K j)) := by
  have shifted (Δ : Str b) : ((unif (Fin t → Str b)).ex fun K => (unif (Fin t → F2)).ex fun c =>
      bitSign (∑ j, c j) * (1 - 2 * f (fun j => K j - c j • Δ) (∑ j, K j))) =
        (unif (Fin t → Str b)).ex fun K => f K (∑ j, K j + Δ) - f K (∑ j, K j) :=
    calc _ = (unif (Fin t → F2)).ex fun c => (unif (Fin t → Str b)).ex fun K =>
          bitSign (∑ j, c j) * (1 - 2 * f K (∑ j, K j + (∑ j, c j) • Δ)) := by
          rw [Law.ex_comm]
          refine Law.ex_congr _ fun c => (ex_unif_comp (law_add_right fun j => c j • Δ) _).symm.trans ?_
          simp only [Pi.add_apply, add_sub_cancel_right, Finset.sum_add_distrib, Finset.sum_smul]
      _ = _ := by
          rw [Law.ex_comm]
          refine Law.ex_congr _ fun K => ?_
          rw [ex_sum_eq_ex_unif (fun _ c => c) ⟨0, pos⟩ (fun _ => rfl)
              fun c : F2 => bitSign c * (1 - 2 * f K (∑ j, K j + c • Δ)),
            ex_unif_F2, bitSign_zero, bitSign_one, zero_smul, one_smul, add_zero]
          ring
  simp only [shifted]
  rw [Law.ex_comm, ← Law.ex_neg]
  exact Law.ex_congr _ fun K => by rw [Law.ex_sub, Law.ex_const, ex_unif_comp (law_add_left _) (f K), neg_sub]

open Classical in
/-- A way to sample the oracle, the messages and Bob's key with the messages first. A frame fixes the messages. Then a hidden
value `ω` is drawn, and the oracle is built from it and a uniform key. If Bob aborts, his key is a fresh string. -/
structure Resampling (Ω : Type) : Type 1 where
  Frame : Type
  frames : Law Frame
  hidden : Frame → Law Ω
  oracle : Frame → Ω → Str b → X → Str b
  Aborts : Frame → Ω → Prop
  (messages messagesOnAbort : Frame → M₁ × M₂)
  same_law : (P.execution.map fun e => (e.1, (e.2.1.1, e.2.2.1), e.2.2.2)) =
    frames.bind fun ξ => (hidden ξ).bind fun ω => (unif (Str b)).bind fun K => (unif (Str b)).map fun fresh =>
      (oracle ξ ω K, if Aborts ξ ω then messagesOnAbort ξ else messages ξ, if Aborts ξ ω then fresh else K)

namespace Resampling
variable {P} (R : P.Resampling Ω) [DecidableEq X]

open Classical in
/-- Eve's advantage is an average of correlations with the XOR of the hidden bits, in each of which her input is fixed. An
execution with an abort contributes nothing, since Bob's key is then uniform and independent of all else. -/
theorem advantage_copies (pos : 0 < t) (Eve) : (P.copies t).advantage Eve =
    |(R.frames.iid (Fin t)).ex fun ξ => (unif (Str b)).ex fun Δ => (unif (Fin t → Str b)).ex fun K =>
      (Law.pi fun j => R.hidden (ξ j)).ex fun ω => if ∃ j, R.Aborts (ξ j) (ω j) then 0 else
        xorCorrelation (Eve (fun j => (R.messages (ξ j)).1, fun j => (R.messages (ξ j)).2) (∑ j, K j))
          (fun j ω c => R.oracle (ξ j) ω (K j - c • Δ)) ω| := by
  let accept (H : Fin t → X → Str b) (m : Fin t → M₁ × M₂) (challenge : Str b) : ℝ :=
    (Eve (fun j => (m j).1, fun j => (m j).2) challenge).acceptance (standardOracle fun x => H x.1 x.2)
  have independent : (P.copies t).advantage Eve =
      |((P.execution.map fun e => (e.1, (e.2.1.1, e.2.2.1), e.2.2.2)).iid (Fin t)).ex fun v =>
        accept (fun j => (v j).1) (fun j => (v j).2.1) (∑ j, (v j).2.2) -
          (unif (Str b)).ex (accept (fun j => (v j).1) fun j => (v j).2.1)| := by
    simp only [advantage_eq, execution_copies, Law.iid, Law.pi_map, Law.ex_map, accept]
  rw [independent, R.same_law]
  simp only [Law.iid, Law.pi_bind, Law.pi_map, ← unif_pi, Law.ex_bind, Law.ex_map]
  rw [← abs_neg, ← Law.ex_neg]
  refine congrArg _ (Law.ex_congr _ fun ξ => ?_)
  simp only [Law.ex_comm (unif _) (Law.pi _)]
  rw [← Law.ex_neg]
  refine Law.ex_congr _ fun ω => ?_
  by_cases abort : ∃ j, R.Aborts (ξ j) (ω j)
  · have ⟨i, aborts⟩ := abort
    have fresh (K : Fin t → Str b) :=
      ex_sum_eq_ex_unif (fun j x => if R.Aborts (ξ j) (ω j) then x else K j) i fun _ => ite_eq_left aborts
    simp only [Law.ex_sub, fresh, Law.ex_const, ite_eq_left abort, sub_self, neg_zero]
  · simp only [ite_eq_right abort, ite_eq_right (not_exists.1 abort _), Law.ex_const]
    rw [real_sub_random pos fun K => accept (fun j => R.oracle (ξ j) (ω j) (K j)) fun j => R.messages (ξ j), neg_neg]
    rfl

variable [Fintype Ω] [DecidableEq Ω] {α β δ ρ : ℝ}

/-- **Lemma 6.3, with aborts** of probability `δ` in each copy. -/
theorem secure_copies (hα : 0 ≤ α) (hβ : 0 ≤ β) (hρ : ρ ∈ Set.Ioc 0 1)
    (adversary : ∀ ξ (K : F2 → Str b), ∃ Γ, IsAdversaryMatrix (R.hidden ξ) (fun ω c => R.oracle ξ ω (K c)) α β Γ)
    (rare : (R.frames.ex fun ξ => (R.hidden ξ).pr (R.Aborts ξ)) ≤ δ) (pos : 0 < t) (T : ℕ) :
    (P.copies t).Secure T ((α + ρ + 2 * δ) ^ t * Real.exp (β * T / ρ)) := by
  intro Eve queries
  have ρ0 := hρ.1
  let cost (ξ : R.Frame) := α + ρ + (R.hidden ξ).pr (R.Aborts ξ) * (1 + ρ)
  have nonneg (ξ) : 0 ≤ cost ξ := by have := (R.hidden ξ).pr_nonneg (R.Aborts ξ); positivity
  have mean : R.frames.ex cost ≤ α + ρ + 2 * δ := by
    have := R.frames.ex_nonneg _ fun ξ => (R.hidden ξ).pr_nonneg (R.Aborts ξ)
    rw [Law.ex_add, Law.ex_const, Law.ex_mul_const]
    linarith [mul_le_mul_of_nonneg_left hρ.2 this]
  calc _ ≤ (R.frames.iid (Fin t)).ex fun ξ => (∏ j, cost (ξ j)) * Real.exp (β * T / ρ) := by
        rw [R.advantage_copies pos]
        refine (Law.abs_ex_le _ _).trans
          (Law.ex_mono _ fun ξ => Law.abs_ex_le_const _ fun Δ => Law.abs_ex_le_const _ fun K => ?_)
        have bound := xorCorrelation_discarding_le (fun j => adversary (ξ j) fun c => K j - c • Δ) hβ hρ
        refine le_of_eq_of_le (by congr!) ((bound _ _).trans
          (mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ => nonneg (ξ j))))
        gcongr
        exact queries _ _
    _ = R.frames.ex cost ^ t * Real.exp (β * T / ρ) := by rw [Law.ex_mul_const, Law.ex_pi_prod _ fun _ => cost]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Law.ex_nonneg _ _ nonneg) mean t) (Real.exp_pos _).le

end Resampling
end QuantumMerkle.Protocol
