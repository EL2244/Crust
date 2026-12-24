import BlockCiphers.Standard.Learning
import Shared.Complexity.Circuit.Boolean
import Shared.Probability.Basic
import Shared.Probability.Sampling

/-! # Rules for learners

A learner may ignore examples. And it is enough to learn under the distributions with rational probabilities, since the error is
continuous in the distribution. -/

noncomputable section
namespace BlockCiphers.Standard
open Complexity Filter

variable {X Y : Type} {q : ℕ}

/-- The error, when each point is a function of fresh uniform coins. -/
theorem predictionError_law {Ω : Type} [Finite Ω] [Nonempty Ω] (A : Learner X Y q) (f : X → Y) (x : Ω → X) :
    predictionError A f (law x) =
      (unif ((Fin q → Ω) × Ω)).pr fun ω => A (fun i => (x (ω.1 i), f (x (ω.1 i))), x ω.2) ≠ f (x ω.2) := by
  rw [predictionError, Law.iid, ← law_pi_eq_pi, ← law_pair]
  rfl

theorem predictionError_le_of_close {D D' : Law X} {ε : ℝ} (close : Close ε D D') (A : Learner X Y q) (f : X → Y) :
    predictionError A f D ≤ predictionError A f D' + (q + 1) * ε :=
  (((close.iid (Fin q)).prod close).mono (by rw [Fintype.card_fin, add_one_mul])).pr_le _

/-- Further examples that are not read do not change the error. -/
theorem predictionError_ignore {q' : ℕ} (A : Learner X Y q) {read : Fin q → Fin q'} (distinct : read.Injective) (f : X → Y)
    (D : Law X) : predictionError (fun p => A (fun i => p.1 (read i), p.2)) f D = predictionError A f D := by
  conv_rhs => rw [predictionError, Law.iid, ← Law.pi_map_comp (fun _ => D) distinct]
  rfl

variable [Bits X] [Bits Y] {task task' : (X → Y) → Law X → Prop} {S S' : ℕ} {ε ε' : ℝ}

theorem CanLearn.mono (h : CanLearn task S ε) (fewer : ∀ f D, task' f D → task f D) (larger : S ≤ S') (laxer : ε ≤ ε') :
    CanLearn task' S' ε' := by
  obtain ⟨r, A, size, learns⟩ := h
  refine ⟨r, fun j p => A j (fun i => p.1 (i.castLE larger), p.2), fun j => ((size j).comp_proj (by fun_prop)).mono larger,
    fun f D given => ?_⟩
  simp only [predictionError_ignore _ (Fin.castLE_injective larger)]
  exact (learns f D (fewer f D given)).trans laxer

/-- The learner's coins may come from any finite set. -/
theorem CanLearn.of_coins {R : Type} [Finite R] [Nonempty R] (A : R → Learner X Y S) (size : ∀ r, HasCirc (A r) S)
    (learns : ∀ f D, task f D → ((unif R).ex fun r => predictionError (A r) f D) ≤ ε) : CanLearn task S ε := by
  have e : Fin (Nat.card R - 1 + 1) ≃ R := (Finite.equivFinOfCardEq (Nat.sub_add_cancel Nat.card_pos).symm).symm
  exact ⟨_, fun j => A (e j), fun _ => size _,
    fun f D given => (ex_unif_equiv e fun r => predictionError (A r) f D).trans_le (learns f D given)⟩

/-- A learner for the distributions with rational probabilities is one for all distributions. -/
theorem CanLearn.of_rational {C : (X → Y) → Prop}
    (h : CanLearn (fun f D => C f ∧ ∃ (m : ℕ) (x : Fin (m + 1) → X), D = law x) S ε) : CanLearn (fun f _ => C f) S ε := by
  obtain ⟨r, A, size, learns⟩ := h
  refine ⟨r, A, size, fun f D given => ?_⟩
  have vanishes := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((S + 1) * D.support.card : ℝ)).const_add ε
  rw [mul_zero, add_zero] at vanishes
  refine ge_of_tendsto' vanishes fun m => ?_
  obtain ⟨x, -, close⟩ := D.exists_law_close (Fin (m + 1))
  refine (Law.ex_mono _ fun j => predictionError_le_of_close close.symm (A j) f).trans ?_
  rw [Law.ex_add, Law.ex_const, Fintype.card_fin, Nat.cast_succ]
  exact add_le_add (learns f _ ⟨given, m, x, rfl⟩) (le_of_eq (by ring))

end BlockCiphers.Standard
