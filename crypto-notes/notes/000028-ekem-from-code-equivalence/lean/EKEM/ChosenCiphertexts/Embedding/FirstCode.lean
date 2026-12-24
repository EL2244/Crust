import EKEM.Background.RandomCodes
import EKEM.ChosenCiphertexts.Embedding.Straighten
import EKEM.Scheme.Graph

/-! # A straightened uniform code is the code of a uniform matrix (Step 5, item 1)

The codes of the admissible matrices are exactly the self-dual codes whose corner is `{z = 0}` and in which no nonzero
codeword has both `x = 0` and a zero second block. Almost all self-dual codes have the second property. -/

noncomputable section
namespace EKEM.Embedding
open Module Matrix QuadraticSpace

theorem cornerFrame_apply (y : Block) (z : Fin (half + w) → F) :
    cornerFrame (y, z) = parts.symm (Fin.append 0 y.1, Fin.append z y.2) := rfl

theorem isFrame_cornerFrame : IsFrame cornerFrame where
  form_eq := fun (y, z) (y', z') => by
    rw [form_eq_parts]
    simp [cornerFrame_apply, form_block, blockDot, dotProduct, Fin.sum_univ_add (a := half + w)]
  eq_zero z zero := funext fun i => by
    simpa only [cornerFrame_apply, zPart_parts_symm, zPart_zero, Fin.append_left, Pi.zero_apply] using
      congrArg (zPart · (i.castAdd w)) zero
  finrank_eq := by rw [finrank_word, finrank_block, finrank_fin_fun]; ring

theorem wordIsometry_cornerFrame (a : Isometries Block) (y : Block) (z : Fin (half + w) → F) :
    wordIsometry 1 1 a (cornerFrame (y, z)) = cornerFrame (a y, z) := by
  have block : (cornerFrame (y, z)).2.2 = y := by
    ext i
    · exact (xPart_natAdd _ i).symm.trans (by rw [cornerFrame_apply, xPart_parts_symm]; exact Fin.append_right ..)
    · exact (zPart_natAdd _ i).symm.trans (by rw [cornerFrame_apply, zPart_parts_symm]; exact Fin.append_right ..)
  rw [wordIsometry_apply, block]
  refine eq_of_parts
    (funext (Fin.addCases (fun i => (xPart_of_lt _ _ i.2).trans ?_) fun i => (xPart_natAdd ..).trans ?_))
    (funext (Fin.addCases (fun i => (zPart_of_lt _ _ i.2).trans ?_) fun i => (zPart_natAdd ..).trans ?_)) <;>
    simp only [cornerFrame_apply, xPart_parts_symm, zPart_parts_symm, Fin.append_left, Fin.append_right]

/-- No nonzero codeword has both `x = 0` and a zero second block, and the corner is `Λ`. -/
def HasCorner (Λ : Submodule F Block) (C : Submodule F Word) : Prop :=
  (∀ z, cornerFrame (0, z) ∈ C → z = 0) ∧ red cornerFrame C = Λ

theorem hasCorner_smul (a : Isometries Block) (Λ : Submodule F Block) (C : Submodule F Word) :
    HasCorner (a • Λ) (wordIsometry 1 1 a • C) ↔ HasCorner Λ C := by
  have mem (y z) : cornerFrame (a y, z) ∈ wordIsometry 1 1 a • C ↔ cornerFrame (y, z) ∈ C := by
    rw [← wordIsometry_cornerFrame, Orthogonal.apply_mem_smul]
  have : a • red cornerFrame C = red cornerFrame (wordIsometry 1 1 a • C) :=
    Orthogonal.smul_eq_iff.2 fun y => by simp only [mem_red, mem]
  simp only [HasCorner, ← this, (MulAction.injective a).eq_iff, ← mem 0, map_zero]

theorem hasCorner_matrixCode (T : Matrix (Fin R) (Fin R) F) :
    HasCorner horizontal (matrixCode T) ↔ ∀ i j : Fin w, T (i.natAdd _) (j.natAdd _) = 0 := by
  have mem (y z) : cornerFrame (y, z) ∈ matrixCode T ↔ (z = fun j => ∑ i, y.1 i * T (i.natAdd _) (j.castAdd w)) ∧
      ∀ j, y.2 j = ∑ i, y.1 i * T (i.natAdd _) (j.natAdd _) := by
    rw [mem_matrixCode, cornerFrame_apply, xPart_parts_symm, zPart_parts_symm, funext_iff, Fin.forall_fin_add,
      funext_iff]
    simp [vecMul, dotProduct, Fin.sum_univ_add (a := half + w)]
  simp only [HasCorner, SetLike.ext_iff, mem_red, mem, exists_eq_left]
  refine ⟨fun h i j => ?_, fun h => by simp [h, funext_iff]⟩
  simpa [Pi.single_apply] using ((h.2 (Pi.single i 1, 0)).2 rfl j).symm

theorem cond_hasCorner : (randomSelfDual Word).cond (HasCorner horizontal) = uniformMatrix.map matrixCode := by
  let code (T : {T // Admissible T}) : {C // C.SelfDual ∧ HasCorner horizontal C} :=
    ⟨matrixCode T, selfDual_matrixCode T.2.1, (hasCorner_matrixCode T).2 T.2.2⟩
  have bij : code.Bijective := by
    refine ⟨fun T T' h => Subtype.ext (graph_injective (t := 0) (t' := 0) ?_).1, fun ⟨C, hC, corner⟩ => ?_⟩
    · rw [graph_eq_withPad, graph_eq_withPad]
      exact congrArg (withPad ·.1 _) h
    · obtain ⟨T, skew, rfl⟩ := exists_matrixCode hC fun c hc x => by
        obtain ⟨v, z, rfl⟩ : ∃ v z, cornerFrame ((0, v), z) = c := by
          refine ⟨zPart c ∘ Fin.natAdd _, zPart c ∘ Fin.castAdd w, eq_of_parts ?_ ?_⟩ <;> funext i <;>
            induction i using Fin.addCases <;>
            simp only [cornerFrame_apply, xPart_parts_symm, zPart_parts_symm, x, Fin.append_left,
              Fin.append_right] <;> rfl
        obtain rfl : v = 0 := corner.2.le (mem_red.2 ⟨z, hc⟩)
        rw [corner.1 z hc]
        exact map_zero _
      exact ⟨⟨T, skew, (hasCorner_matrixCode T).1 corner⟩, rfl⟩
  have zero : Nonempty {T // Admissible T} := ⟨0, by simp [Admissible]⟩
  have nonempty := zero.map code
  rw [randomSelfDual, Law.cond_cond (pr_unif_pos (nonempty_subtype.1 nonempty)), uniformMatrix, unif_cond_eq_law,
    unif_cond_eq_law, law_map, ← law_comp (law_bijective bij)]

/-- The isometry that straightens the code `C`. -/
def straightening (C : Submodule F Word) : Isometries Word := wordIsometry 1 1 (straightener (red cornerFrame C))

theorem close_straightened :
    Close (1 / 2 ^ 1000) ((randomSelfDual Word).map fun C => straightening C • C) (uniformMatrix.map matrixCode) := by
  let μ := randomSelfDual Word
  let label (C : Submodule F Word) := (∀ z, cornerFrame (0, z) ∈ C → z = 0, red cornerFrame C)
  let W := LinearMap.range (cornerFrame ∘ₗ .inr F Block _)
  -- Given its corner, the code is moved by a fixed isometry.
  have := Close.of_bad μ (f := fun C => (μ.cond (label · = label C)).map fun C => straightening C • C)
    (g := fun _ => uniformMatrix.map matrixCode) (bad := fun C => ¬ (C ∈ μ.support ∧ C ⊓ W = ⊥)) fun C good => by
      obtain ⟨mem, misses⟩ := not_not.1 good
      have good (z) (hz : cornerFrame (0, z) ∈ C) : z = 0 := isFrame_cornerFrame.eq_zero z (misses.le ⟨hz, z, rfl⟩)
      have same : (label · = label C) = HasCorner (red cornerFrame C) := funext fun C' => by
        simp only [label, HasCorner, eq_true good, Prod.mk.injEq, eq_iff_iff, iff_true]
      rw [same, ← cond_hasCorner,
        ← (straightener_spec (isFrame_cornerFrame.selfDual_red (mem_support_randomSelfDual.1 mem))).2]
      refine Law.ext' fun φ => Eq.trans (Law.ex_congr_support (μ.cond _) fun C' hC' => ?_)
        (invariant_randomSelfDual.ex_cond _ (hasCorner_smul _ _) φ)
      rw [← ((Law.mem_support_cond (Law.pr_pos_iff.2 ⟨C, mem, good, rfl⟩)).1 hC').2.2]
      rfl
  rw [← Law.bind_map, ← Law.map_bind μ label fun l => μ.cond (label · = l), Law.map_bind_cond, Law.bind_const] at this
  refine this.mono ((μ.pr_mono_support fun C mem bad misses => bad ⟨mem, misses⟩).trans (pr_inf_ne_bot (U := W) ?_))
  have : finrank F W ≤ _ := LinearMap.finrank_range_le _
  rw [finrank_fin_fun] at this
  have := w_eq
  rw [finrank_word, R]
  omega

/-- A uniform pad on the code of `T` is given by a uniform vector `t`. -/
theorem ex_withPad_matrixCode (T : Matrix (Fin R) (Fin R) F) (φ : Padded → ℝ) :
    ((unif Word).ex fun θ => φ (withPad (matrixCode T) θ)) = (unif (Fin R → F)).ex fun t => φ (graph T t) := by
  rw [← ex_unif_comp (law_bijective parts.symm.bijective), ex_unif_pair]
  refine (Law.ex_congr _ fun x => ?_).trans (Law.ex_const ..)
  refine Eq.trans (Law.ex_congr _ fun z => congrArg φ (Submodule.ext fun c => ?_))
    (ex_unif_comp (law_add_left (T *ᵥ x)) fun t => φ (graph T t))
  rw [mem_withPad, mem_graph, mem_matrixCode]
  refine and_congr_right fun h => Eq.congr_right ?_
  rw [form_eq_parts, xPart_parts_symm, zPart_parts_symm, h, dotProduct_add, dotProduct_mulVec, dotProduct_comm,
    dotProduct_comm z]

end EKEM.Embedding
