import LinearLength.Blocks.Shape
import LinearLength.Hexagon
import LinearLength.Parameters
import Shared.LinearAlgebra.GrowthTactic

/-! # The two families of lists: linearly many equations, and expansion -/

noncomputable section

namespace LinearLength
open Filter Finset Hypergraph

variable {η : ℝ} {θ : Directions η} {H : ℕ → Triples} {D : ℕ}

theorem M_Hkey (B : Hypergraph 15) : (Hkey B).M = B.M * 6 := M_triples ..

theorem M_Hct (B : Hypergraph 15) : (Hct B).M = B.M * 9 := M_triples ..

theorem Hkey_mem_schemeLists : (fun m => Hkey (blocks θ m)) ∈ schemeLists θ := .inl rfl

theorem Hct_mem_schemeLists : (fun m => Hct (blocks θ m)) ∈ schemeLists θ := .inr rfl

theorem M_schemeLists (mem : H ∈ schemeLists θ) (m : ℕ) : (blocks θ m).M ≤ (H m).M ∧ (H m).M ≤ 9 * (blocks θ m).M := by
  obtain rfl | rfl := mem <;> simp only [M_Hkey, M_Hct] <;> omega

/-- An unknown that occurs in the triples of one block occurs in those of all its blocks. -/
theorem Hypergraph.IsPartite.card_edgesAt_le {k : ℕ} {B : Hypergraph k} (partite : B.IsPartite) {ι : Type} [Fintype ι]
    {pattern : ι → Fin 3 → Fin k} {distinct} {v : B.Unknown} (used : v ∈ (B.triples pattern distinct).unknownsOf univ) :
    #(B.edgesAt v) ≤ #((B.triples pattern distinct).edgesAt v) := by
  obtain ⟨⟨e₀, l⟩, -, i, rfl⟩ := mem_unknownsOf.1 used
  refine card_le_card_of_injOn (·, l) (fun e he => ?_) fun _ _ _ _ => congrArg Prod.fst
  obtain ⟨p, same⟩ := mem_edgesAt.1 he
  obtain rfl := partite _ _ _ _ same
  exact mem_edgesAt.2 ⟨i, same⟩

/-- **There are `O(N)` equations.** -/
theorem linearly_many_equations : LinearlyManyEquations := by
  intro η θ H mem m q
  have degree : (blocks θ m).DegreeAtMost q := fun v => ((Blocks.card_edgesAt v).trans θ.card_eq).le
  have above : (H m).DegreeAtMost (3 * q) := by
    obtain rfl | rfl := mem
    exacts [corners_overlap_little.degreeAtMost _ degree, lines_overlap_little.degreeAtMost _ degree]
  refine ⟨fun v used => mem_Icc.2 ⟨θ.card_eq.ge.trans ?_, above v⟩, by linarith [above.mul_M_le]⟩
  obtain rfl | rfl := mem <;> exact (Blocks.card_edgesAt v).ge.trans (Blocks.isPartite.card_edgesAt_le used)

/-- Lemma 4.1 for a family. Either list contains at most `27 M` unknowns, if there are `M` blocks. -/
theorem areExpanders_of_isSparse {B : ℕ → Hypergraph 15} {R : ℝ → ℝ} {radius : ℕ → ℝ}
    (grow : Tendsto (fun m => (B m).M) atTop atTop) (degree : ∀ m, (B m).DegreeAtMost D)
    (sparse : ∀ᶠ m in atTop, (B m).IsSparse (radius (B m).M))
    (smaller : ∀ᶠ M : ℕ in atTop, ∀ N : ℕ, N ≤ 27 * M → R N ≤ radius M) :
    AreExpanders (fun m => Hkey (B m)) (3 * D) R ∧ AreExpanders (fun m => Hct (B m)) (3 * D) R := by
  have family (H : ℕ → Triples) (size : ∀ m, (B m).M ≤ (H m).M ∧ (H m).M ≤ 9 * (B m).M)
      (expands : ∀ m r, (B m).IsSparse r → IsExpander (H m) (3 * D) r) : AreExpanders H (3 * D) R := by
    refine ⟨tendsto_atTop_mono (fun m => (size m).1) grow, ?_⟩
    filter_upwards [sparse, grow.eventually smaller] with m sparse smaller
    exact expands m _ (Expands.mono sparse le_rfl (smaller _ (by linarith [(H m).N_le, (size m).2])))
  exact ⟨family _ (fun m => by rw [M_Hkey]; omega) fun m r sparse => (triples_expand _ D r sparse (degree m)).1,
    family _ (fun m => by rw [M_Hct]; omega) fun m r sparse => (triples_expand _ D r sparse (degree m)).2⟩

/-- **The scheme's lists are expanders,** because the blocks are sparse. -/
theorem lists_expand : ListsExpand := by
  intro η θ
  obtain ⟨δ, pos, sparse⟩ := Blocks.exists_isSparse θ
  have smaller : ∀ᶠ M : ℕ in atTop, ∀ N ≤ 27 * M, (N : ℝ) ^ (δ / 2) ≤ (M : ℝ) ^ δ := by
    filter_upwards [show ∀ᶠ M : ℕ in atTop, (27 * M : ℝ) ^ (δ / 2) ≤ (M : ℝ) ^ δ by growth] with M large N le
    exact (Real.rpow_le_rpow N.cast_nonneg (by exact_mod_cast le) (by positivity)).trans large
  have both := areExpanders_of_isSparse (R := (· ^ (δ / 2))) (Blocks.tendsto_M θ)
    (fun _ => Blocks.degreeAtMost) sparse smaller
  rw [θ.card_eq] at both
  refine ⟨δ / 2, by positivity, ?_⟩
  rintro H (rfl | rfl)
  exacts [both.1, both.2]

end LinearLength
