import MonotoneMatching.Circuits.Building
import MonotoneMatching.Consequences.Components
import MonotoneMatching.Graph.Hardness

/-!
# The lower bounds are about circuits that exist

`NeedsExponentialSize` would hold trivially of a task that no circuit performs. But monotone circuits decide exactly the
monotone properties, and each of the properties in the statements is monotone. Nor does the bound hold on every graph that has
a perfect matching.
-/

namespace MonotoneMatching

/-- A property of finitely many variables has a monotone circuit if and only if it is monotone. -/
theorem exists_decides_iff {ι : Type} [Fintype ι] {P : Set ι → Prop} :
    (∃ C : MonotoneCircuit ι, C.Decides P) ↔ Monotone P := by
  classical
  refine ⟨fun ⟨C, decides⟩ X Y hXY hX => (decides Y).1 (((decides X).2 hX).mono hXY), fun mono => ?_⟩
  obtain ⟨C, decides, -⟩ := exists_circuit_dnf fun X : {X : Finset ι // P X} => (X.1 : Set ι)
  refine ⟨C, fun X => (decides X).trans ⟨fun ⟨T, hT⟩ => mono hT T.2, fun hX => ?_⟩⟩
  exact ⟨⟨X.toFinset, by simpa⟩, by simp⟩

/-- Each of the tasks for which there is a lower bound can be performed. -/
theorem tasks_are_possible {n : ℕ} (Γ : BipartiteGraph (Fin n)) :
    (∃ C : MonotoneCircuit _, C.DecidesWithin Γ HasPerfectMatching ∧ C.Separates Γ) ∧
    (∃ C : MonotoneCircuit _, C.DecidesWithin Γ AllComponentsEven) ∧
    ∀ (F : Type) [Field F], ∃ C : MonotoneCircuit _, C.DecidesWithin Γ (SpansOnes F) := by
  have within {P : BipartiteGraph (Fin n) → Prop} (mono : Monotone P) : ∃ C : MonotoneCircuit _, C.DecidesWithin Γ P :=
    (exists_decides_iff.2 mono).imp fun _ decides X _ => decides X
  have span (F : Type) [Field F] : ∃ C : MonotoneCircuit _, C.DecidesWithin Γ (SpansOnes F) :=
    within fun _ _ hXY hX => Submodule.span_mono (Set.image_mono hXY) hX
  refine ⟨?_, (span (ZMod 2)).imp fun _ decides X inside => (decides X inside).trans spansOnes_zmod_two, span⟩
  obtain ⟨C, decides⟩ := within (P := HasPerfectMatching) fun _ _ hXY hX => hX.mono hXY
  exact ⟨C, decides, decides.separates⟩

/-- On the subgraphs of a single perfect matching, the problem is an AND of `n` variables. -/
theorem not_needsExponentialSize_diagonal :
    ¬NeedsExponentialSize fun n C => C.DecidesWithin {e : Fin n × Fin n | e.1 = e.2} HasPerfectMatching := by
  rintro ⟨c, hc, n₀, bound⟩
  have base : (1 : ℝ) < 2 ^ c := Real.one_lt_rpow one_lt_two hc
  have slow := (tendsto_pow_const_div_const_pow_of_one_lt 2 base).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num))
  obtain ⟨n, small, large⟩ := (slow.and (Filter.eventually_ge_atTop (n₀ + 1))).exists
  obtain ⟨C, decides, size⟩ := exists_circuit_dnf fun _ : Unit => {e : Fin n × Fin n | e.1 = e.2}
  have := bound n (by omega) C fun X inside => by
    rw [decides X, hasPerfectMatching_iff]
    refine ⟨fun ⟨_, all⟩ => ⟨1, fun u => all rfl⟩, fun ⟨σ, edges⟩ => ⟨(), ?_⟩⟩
    rintro ⟨u, w⟩ (rfl : u = w)
    simpa only [← show u = σ u from inside (edges u)] using edges u
  rw [size, Real.rpow_mul_natCast zero_le_two] at this
  rw [div_lt_iff₀ (by positivity)] at small
  have one : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit] at this
  push_cast at this
  nlinarith

end MonotoneMatching
