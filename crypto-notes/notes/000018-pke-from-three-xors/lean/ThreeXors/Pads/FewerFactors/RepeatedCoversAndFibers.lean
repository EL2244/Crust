import ThreeXors.Pads.Splitting.SpaceOfRemainders
import ThreeXors.ThinTables.Tables.IndicatorsOfSubcubes
import Foundations.Bits.DegreeSmul
import Foundations.Math.Growth
import Foundations.Notions.EveryLength
import Foundations.Prob.Hits
import Foundations.Prob.Independent
import Foundations.Prob.MapsIn
import Foundations.Program.Closure

/-! # Covering, and leftovers fiber by fiber

Two tools for Lemma 18.23: a short list of samples can satisfy each of many demands t times (`exists_cover_many`), and a
table is a leftover if it is blind to t columns after each fixing of some other coordinates (`thin_of_fibers`). -/

open scoped Classical

noncomputable section
namespace Pke.LocalGenerators
open Finset Pke.Keys Pke.BiasedNoise

/-- The covering lemma (Lemma 12.14). If a uniform sample satisfies each of `2 ^ T` demands with probability at least
`1 / Q`, then some list of `2 Q (1 + T + t)` samples satisfies every demand `t` times. -/
theorem exists_cover_many {ι Ω Task : Type} [Fintype ι] [Finite Ω] [Nonempty Ω] [Fintype Task]
    {serves : Ω → Task → Prop} {Q T t : ℕ} (hQ : 0 < Q) (h : ∀ a, 1 / (Q : ℝ) ≤ (unif Ω).pr fun ω => serves ω a)
    (hT : Fintype.card Task ≤ 2 ^ T) (hι : 2 * Q * (1 + T + t) ≤ Fintype.card ι) :
    ∃ e : ι → Ω, ∀ a, ∃ s : Finset ι, #s = t ∧ ∀ i ∈ s, serves (e i) a := by
  classical
  have missed (a : Task) : Rare (1 + T) fun e : ι → Ω => #{i | serves (e i) a} ≤ t := rare_card_le hQ (h a) hι
  obtain ⟨e, he⟩ := exists_not_of_rare (Rare.exists_mem univ hT fun a _ => missed a)
  refine ⟨e, fun a => ?_⟩
  have big : t ≤ #{i | serves (e i) a} := le_of_lt (not_le.1 fun le => he ⟨a, mem_univ a, le⟩)
  obtain ⟨s, sub, card⟩ := exists_subset_card_eq big
  exact ⟨s, card, fun i hi => (mem_filter.1 (sub hi)).2⟩

/-- A table is a leftover if, for each value `w` of the coordinates in `G`, it is blind to `t` columns of `P`, which may
depend on `w`. -/
theorem thin_of_fibers {X : Type} [Fintype X] [DecidableEq X] {G P : Finset X} {c t : ℕ} (col : X → Fin c)
    (hP : Disjoint G P) {T : Table X}
    (h : ∀ w : X → F2, (∀ c ∉ G, w c = 0) → ∃ s : Finset (Fin c), #s = t ∧
      ∀ x x', (∀ c ∈ G, x c = w c) → (∀ c ∉ Keys.Node.columns P col s, x c = x' c) → T x = T x') :
    T ∈ Keys.Node.thin ∅ (fun _ : Unit => P) (fun _ => col) t := by
  -- Write the table as the sum of its fibers over G. The indicator of a fiber is blind to all of P.
  rw [← one_mul T, ← sum_agreeOn G, sum_mul]
  refine sum_mem fun w hw => ?_
  obtain ⟨s, hs, hj⟩ := h w (mem_cubeOn.1 hw)
  refine Keys.Node.mem_thin (G := fun _ : Unit => P) (col := fun _ => col) () hs fun x x' e => ?_
  have sub : Keys.Node.columns P col s ⊆ P := filter_subset _ _
  rw [Pi.mul_apply, Pi.mul_apply, ← agreeOn_mem_Bl (hP.mono_right sub) w x x' e]
  rcases F2.eq_zero_or_one (BiasedNoise.agreeOn G w x) with h0 | h1
  · simp [h0]
  · rw [hj x x' (agreeOn_eq_one.1 h1) e]

end Pke.LocalGenerators
