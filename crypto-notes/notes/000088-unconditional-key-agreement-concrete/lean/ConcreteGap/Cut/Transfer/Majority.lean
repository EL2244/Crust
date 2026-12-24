import ConcreteGap.Cut.Transfer.Invariance
import ConcreteGap.Cut.Transfer.Concentration

/-!
# Three edges and their vertex

A vertex takes the majority of its three edges. If the edges are fair and every two of them are both positive with the same
probability, this one number determines how often any two of the four colors differ.
-/

noncomputable section
namespace ConcreteGap.Gaussian
open MeasureTheory

variable {ι : Type} [Fintype ι] {E : Fin 3 → (ι → ℝ) → Prop}

/-- At least two of three events happen. -/
def Majority (E : Fin 3 → (ι → ℝ) → Prop) (x : ι → ℝ) : Prop := (E 0 x ∧ E 1 x) ∨ (E 0 x ∧ E 2 x) ∨ (E 1 x ∧ E 2 x)

omit [Fintype ι] in
theorem Majority.mono {x x' : ι → ℝ} (le : ∀ i, E i x → E i x') : Majority E x → Majority E x' :=
  .imp (.imp (le 0) (le 1)) (.imp (.imp (le 0) (le 2)) (.imp (le 1) (le 2)))

theorem isFair_majority (fair : ∀ i, IsFair (E i)) : IsFair (Majority E) where
  measurable :=
    have m (i : Fin 3) := (fair i).measurable
    ((m 0).and (m 1)).or (((m 0).and (m 2)).or ((m 1).and (m 2)))
  either x := by
    have := (fair 0).either x
    have := (fair 1).either x
    have := (fair 2).either x
    unfold Majority; grind
  not_both := by
    filter_upwards [(fair 0).not_both, (fair 1).not_both, (fair 2).not_both] with x _ _ _
    unfold Majority; grind

/-- If every two edges are both positive with probability `b`, then each is in the minority with probability `1/2 - b`. This
bounds how often the three edges disagree, how often two given ones do, and how often one differs from the vertex. -/
theorem measure_three (fair : ∀ i, IsFair (E i)) {b : ℝ} (pair : ∀ k, (stdGaussian ι).real {x | E (k + 1) x ∧ E (k + 2) x} = b) :
    (stdGaussian ι).real {x | ∃ i j, ¬(E i x ↔ E j x)} ≤ 3 * (1 / 2 - b) ∧
      (∀ i j, (stdGaussian ι).real {x | ¬(E i x ↔ E j x)} ≤ 2 * (1 / 2 - b)) ∧
      ∀ i, (stdGaussian ι).real {x | ¬(E i x ↔ Majority E x)} ≤ 1 / 2 - b := by
  classical
  have mX : Measurable fun x i => E i x := Measurable.of_eval fun i => (fair i).measurable
  obtain ⟨μ, law⟩ := exists_isLawOf mX
  have mean (P : (Fin 3 → Prop) → Prop) [DecidablePred P] :
      (μ.ex fun e => if P e then 1 else 0) = (stdGaussian ι).real {x | P fun i => E i x} :=
    (law _).trans (integral_ite_one ((measurable_of_finite P).comp mX).setOf)
  -- The edge `i` is in the minority.
  have minority (i : Fin 3) : (stdGaussian ι).real {x | ¬(E i x ↔ Majority E x)} = 1 / 2 - b := by
    let both (k : Fin 3) (e : Fin 3 → Prop) : ℝ := if e (k + 1) ∧ e (k + 2) then 1 else 0
    have pair (k : Fin 3) : μ.ex (both k) = b := (mean _).trans (pair k)
    have half : (μ.ex fun e => if e i then 1 else 0) = 1 / 2 := (mean _).trans (fair i).half
    refine (mean fun e => ¬(e i ↔ (e 0 ∧ e 1) ∨ (e 0 ∧ e 2) ∨ (e 1 ∧ e 2))).symm.trans ?_
    trans μ.ex fun e => (if e i then 1 else 0) + both i e - both (i + 1) e - both (i + 2) e
    · refine congrArg _ (funext fun e => ?_)
      clear half pair mean
      by_cases h0 : e 0 <;> by_cases h1 : e 1 <;> by_cases h2 : e 2 <;> fin_cases i <;> simp [both, h0, h1, h2]
    · rw [Law.ex_sub, Law.ex_sub, Law.ex_add, half, pair, pair, pair]; ring
  refine ⟨?_, fun i j => ?_, fun i => (minority i).le⟩
  · refine le_trans (measureReal_mono fun x ⟨i, j, differ⟩ => ?_)
      ((measureReal_exists_le fun i x => ¬(E i x ↔ Majority E x)).trans_eq (by simp only [minority, Fin.sum_univ_three]; ring))
    exact not_forall.1 fun all => differ ((all i).trans (all j).symm)
  · refine le_trans (measureReal_mono fun x differ => ?_)
      ((measureReal_union_le {x | ¬(E i x ↔ Majority E x)} {x | ¬(E j x ↔ Majority E x)}).trans_eq
        (by rw [minority, minority]; ring))
    exact not_and_or.1 fun both => differ (both.1.trans both.2.symm)

end ConcreteGap.Gaussian
