import LearningDnf.Learning.Learners

/-! # Labels that cannot be predicted look random -/

noncomputable section
namespace LearningDnf.HardCore
open Pke Finset Chance

variable {s N : ℕ} {ε : ℝ}

/-- A bit that cannot be predicted looks uniform. -/
theorem indist_of_unpredictable {α : Type} [Bits α] {μ : Law (α × F2)}
    (hard : ∀ P : α → F2, HasCirc P (s + 1) → 1 / 2 - ε ≤ μ.pr fun p => P p.1 ≠ p.2) :
    μ ≈[s, ε] (unif F2).bind fun b => μ.map fun p => (p.1, b) := by
  intro D small
  -- Each way to fix the test's last bit gives a predictor, and so does its negation.
  have errs (b c : F2) := hard (fun z => D (z, b) + c)
    ((small.comp_proj (f := fun z => (z, b)) (by fun_prop)).op (· + ·) ((IsProj.const c).hasCirc (s := 0)))
  have negate (b : F2) : (μ.pr fun p => D (p.1, b) + 1 ≠ p.2) = 1 - μ.pr fun p => D (p.1, b) + 0 ≠ p.2 :=
    (pr_congr _ fun _ => (by decide : ∀ a y : F2, a + 1 ≠ y ↔ ¬a + 0 ≠ y) _ _).trans (μ.pr_not _)
  have count : (μ.pr fun p => D p = 1) + (μ.pr fun p => D p = 1) + (μ.pr fun p => D (p.1, 1) + 0 ≠ p.2) =
      (μ.pr fun p => D (p.1, 0) = 1) + (μ.pr fun p => D (p.1, 1) = 1) + μ.pr fun p => D (p.1, 0) + 0 ≠ p.2 := by
    simp only [Law.pr_eq, ← Law.ex_add]
    refine ex_congr _ fun ⟨z, y⟩ => ?_
    rcases F2.eq_zero_or_one y with rfl | rfl <;> rcases F2.eq_zero_or_one (D (z, 0)) with h₀ | h₀ <;>
      rcases F2.eq_zero_or_one (D (z, 1)) with h₁ | h₁ <;> simp [h₀, h₁]
  simp only [Law.pr_bind, Law.pr_map, ex_unif_F2]
  exact abs_le.2 ⟨by linarith [errs 0 0, errs 1 1, negate 1], by linarith [errs 0 1, errs 1 0, negate 0]⟩

/-- If a new label cannot be predicted from the examples, then the labels of the examples look random. They are replaced by
uniform bits one at a time. -/
theorem labels_look_random {Ω Ξ : Coins} {A : Type} [Fintype A] (f : Ω → V N → F2) (point : Ω → Ξ → V N)
    (hard : ∀ P : Predictor N A, HasCirc P (s + 1) → 1 / 2 - ε ≤ (unif Ω).ex fun ω => Target.error ⟨f ω, Ξ, point ω⟩ P) :
    PseudorandomGiven s (Fintype.card A * ε)
      (fun (p : Ω × (A → Ξ)) a => point p.1 (p.2 a)) fun p a => f p.1 (point p.1 (p.2 a)) := by
  classical
  let hybrid (U : Finset A) : Law ((A → V N) × (A → F2)) := (unif (A → F2)).bind fun u => (unif Ω).bind fun ω =>
    law fun X : A → Ξ => (fun a => point ω (X a), fun a => if a ∈ U then u a else f ω (point ω (X a)))
  have one_label := indist_of_unpredictable (α := (A → Example N) × V N) (s := s) (ε := ε)
    (μ := (unif Ω).bind fun ω => (unif (A → Ξ)).bind fun X => law fun ξ : Ξ =>
      ((fun a => (point ω (X a), f ω (point ω (X a))), point ω ξ), f ω (point ω ξ))) hard
  have step (a : A) (U : Finset A) (new : a ∉ U) : hybrid U ≈[s, ε] hybrid (insert a U) := by
    have := Indist.bind (unif (A → F2)) fun u => one_label.map_proj
      (f := fun z => (fun b => if b = a then z.1.2 else (z.1.1 b).1,
        fun b => if b = a then z.2 else if b ∈ U then u b else (z.1.1 b).2)) (by fun_prop)
    refine (congrArg₂ (Indist s ε) (Law.ext' fun φ => ?_) (Law.ext' fun φ => ?_)).mpr this
    · simp only [hybrid, law, Law.ex_bind, Law.ex_map]
      refine ex_congr _ fun u => ex_congr _ fun ω => (ex_update a _).trans (ex_congr _ fun X => ex_congr _ fun ξ => ?_)
      refine congrArg φ (Prod.ext (funext fun b => ?_) (funext fun b => ?_)) <;> by_cases h : b = a <;> simp [h, new]
    · simp only [hybrid, law, Law.ex_bind, Law.ex_map]
      refine (ex_update a _).trans (ex_congr _ fun u => ex_congr _ fun y => ex_congr _ fun ω =>
        (ex_update a _).trans (ex_congr _ fun X => ex_congr _ fun ξ => ?_))
      refine congrArg φ (Prod.ext (funext fun b => ?_) (funext fun b => ?_)) <;> by_cases h : b = a <;> simp [h]
  have all := (Indist.chain_insert (fun _ => 0) (e := fun _ => ε) (fun a U new _ => (step a U new).symm) univ).symm
  rw [sum_const, card_univ, nsmul_eq_mul] at all
  refine (congrArg₂ (Indist s _) ?_ ?_).mpr all
  · simp only [hybrid, notMem_empty, ite_false, Law.bind_const]
    exact law_prod _
  · simp only [hybrid, mem_univ, ite_true]
    exact (law_prod' _).trans (Law.bind_congr _ fun u => law_prod _)

end LearningDnf.HardCore
