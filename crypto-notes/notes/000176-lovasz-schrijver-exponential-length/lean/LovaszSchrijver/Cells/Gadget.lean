import LovaszSchrijver.Cells.Frames
import LovaszSchrijver.Cells.ThreeLines
import LovaszSchrijver.Cells.Expansion
import LovaszSchrijver.Cells.SecondMoments
import Shared.Probability.Concentration.Moments

/-!
# The cells of rows and of columns have the properties that we need

Both kinds of cells are arrays with marks, so they have few spikes (`Cells/ThreeLines`). A block hides its bit because a
fixed function is unlikely to look at the marked entries (`Cells/SecondMoments`), and a pointer hides its bit because it has
a choice of `L` independent masks. So both kinds of cells expand in juntas (`Cells/Expansion`).
-/

noncomputable section

namespace LSLowerBound
open Arrays

/-- Adding bits to the masks of a frame permutes its cells. -/
def addToMasks {J P : Type} (b : J → Bool) : (J → P × Bool) ≃ (J → P × Bool) :=
  Function.Involutive.toPerm (fun m j => ((m j).1, (m j).2 ^^ b j)) fun m => by simp

theorem addToMasks_apply {J P : Type} (b : J → Bool) (m : J → P × Bool) (j : J) :
    addToMasks b m j = ((m j).1, (m j).2 ^^ b j) := rfl

/-- The mean square of an average of `|J|` independent variables of mean zero. -/
theorem ex_average_sq {J S : Type} [Fintype J] [Nonempty J] [Finite S] [Nonempty S] (d : J → S → ℝ)
    (centered : ∀ j, (unif S).ex (d j) = 0) :
    ((unif (J → S)).ex fun m => ((unif J).ex fun j => d j (m j)) ^ 2) =
      1 / Fintype.card J * (unif J).ex fun j => (unif S).ex fun s => d j s ^ 2 := by
  classical
  simp only [ex_unif J, div_pow, Law.ex_div_const]
  rw [unif_fun, Law.ex_pi_sum_sq (X := d) (zero := fun j _ => centered j)]
  ring

variable (ι Z : Type) [Fintype ι] [Fintype Z] [AddCommGroup Z] {k : ℕ} {ε : ℝ}

/-! ## Rows -/

/-- A pointer hides its bit. -/
theorem hidesBit_pointer : HidesBit (pointerCell (Z := Z)) (2 / Fintype.card Z) where
  nonneg := by positivity
  unbiased b f := by
    simp only [pointerCell, ex_law]
    rw [Law.ex_comm, ex_unif_pair f, ex_unif_pair (Ξ := Plane Z), unif_fun]
    refine Law.ex_congr _ fun array => ?_
    rw [Law.ex_pi_apply (fun _ => unif (Plane Z × Bool)) array fun m => f ((array, m.1), m.2 ^^ b), ex_unif_pair]
    cases b <;> simp [ex_unif_bool, add_comm]
  close f := by
    simp only [pointerCell, ex_law, ← Law.ex_sub]
    rw [ex_average_sq (fun array (m : Plane Z × Bool) => f ((array, m.1), m.2 ^^ false) - f ((array, m.1), m.2 ^^ true))
      fun array => by simp [ex_unif_pair (Ω := Bool), ex_unif_bool]]
    rw [show (2 / Fintype.card Z : ℝ) ^ 2 = 1 / Fintype.card (Plane Z) * 4 by
      rw [Fintype.card_prod]; push_cast; ring, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Law.ex_const_mul _ 4, ex_unif_pair (Ω := Bool), ex_unif_pair (Ξ := Plane Z)]
    refine Law.ex_mono _ fun array => ?_
    rw [ex_unif_pair]
    refine Law.ex_mono _ fun p => ?_
    simp only [ex_unif_bool, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true]
    linarith [sq_nonneg (f ((array, p), false) + f ((array, p), true))]

/-- The frame is a tuple of arrays, and a row marks one entry in each. -/
theorem fewSpikes_rows (s : ι → Bool) : FewSpikes (law fun frame : ι → Marks Z => rowCell frame s) := by
  let row : (ι → Plane Z × Plane Z × Bool) ≃ (ι → Pointer Z) :=
    (Equiv.piCongrRight fun _ => (Equiv.prodAssoc ..).symm).trans (addToMasks s)
  refine ((tame_marked ι Z (Plane Z × Bool)).map (Equiv.curry ..) row).fewSpikes (fun φ => ?_)
    ((hidesBit_pointer Z).unbiased_pi s)
  simp only [rowCell, pointerCell, ← law_pi_eq_pi, ex_law, Law.ex_map, Law.ex_bind]
  rw [Law.ex_comm, ← ex_unif_equiv (Equiv.curry ι (Plane Z) (Plane Z × Bool))]
  rfl

/-- **The cells of rows.** Here `2 / |Z|` is `2 / √L`. -/
theorem isCellSystem_rows
    (hε : ((Fintype.card ι).choose (k + 1) * (2 / Fintype.card Z : ℝ) ^ (k + 1)) ^ 2 ≤ ε) :
    IsCellSystem (rowCell (ι := ι) (Z := Z)) k ε where
  same_law σ τ := by
    rw [← law_equiv (Equiv.piCongrRight fun i => addToMasks fun _ => τ i ^^ σ i)]
    simp [rowCell, pointerCell, addToMasks_apply]
  unbiased := (hidesBit_pointer Z).unbiased_pi
  few_spikes := fewSpikes_rows ι Z
  expands := (hidesBit_pointer Z).expandsInJuntas hε

/-! ## Columns -/

variable [DecidableEq Z]

theorem blockCell_eq_planted (marks : Marks Z) (b : Bool) : blockCell marks b = planted (addToMasks (fun _ => b) marks) :=
  law_congr fun _ => funext fun p => by by_cases h : p.2 = (marks p.1).1 <;> simp [addToMasks_apply, h]

/-- A block hides its bit. -/
theorem hidesBit_block : HidesBit (blockCell (Z := Z)) (2 / Fintype.card Z) where
  nonneg := by positivity
  unbiased b f := by
    simp only [blockCell_eq_planted]
    rw [ex_unif_equiv (addToMasks _) fun m => (planted m).ex f, ex_planted fun _ => f, Law.ex_const]
  close f := by
    have near (b) := (ex_unif_equiv (addToMasks fun _ => b) _).trans_le (planted_variance_le f)
    simp only [← blockCell_eq_planted] at near
    calc _ ≤ (unif (Marks Z)).ex fun m => 2 * ((blockCell m false).ex f - (unif (Block Z)).ex f) ^ 2 +
          2 * ((blockCell m true).ex f - (unif (Block Z)).ex f) ^ 2 := Law.ex_mono _ fun m => by
          linarith [sq_nonneg ((blockCell m false).ex f + (blockCell m true).ex f - 2 * (unif (Block Z)).ex f)]
      _ ≤ 4 * (1 / Fintype.card (Plane Z) * (unif (Block Z)).ex fun y => f y ^ 2) := by
          simp only [Law.ex_add, Law.ex_const_mul]
          linarith [near false, near true]
      _ = _ := by rw [Fintype.card_prod]; push_cast; ring

/-- The marks of all the arrays of all the blocks, for the cell `σ`. -/
def allMarks (σ : ι → Bool) : (ι → Marks Z) ≃ (ι × Plane Z → Plane Z × Bool) :=
  (Equiv.curry ..).symm.trans (addToMasks fun j => σ j.1)

/-- The arrays, grouped into blocks. -/
def toBlocks : ((ι × Plane Z) × Plane Z → Bool) ≃ (ι → Block Z) :=
  ⟨fun a i p => a ((i, p.1), p.2), fun y p => y p.1.1 (p.1.2, p.2), fun _ => rfl, fun _ => rfl⟩

theorem columnCell_eq_planted (frame : ι → Marks Z) (σ : ι → Bool) :
    columnCell frame σ = (planted (allMarks ι Z σ frame)).map (toBlocks ι Z) := by
  simp only [columnCell, blockCell, ← law_pi_eq_pi, planted, law_map]
  rw [← law_equiv (toBlocks ι Z)]
  refine law_congr fun _ => funext fun i => funext fun p => ?_
  by_cases h : p.2 = (frame i p.1).1 <;> simp [toBlocks, allMarks, Equiv.curry, addToMasks_apply, h]

/-- A column is a tuple of arrays, and the frame marks one entry in each. -/
theorem fewSpikes_columns (σ : ι → Bool) : FewSpikes (law fun frame : ι → Marks Z => columnCell frame σ) := by
  refine ((tame_marked (ι × Plane Z) Z Bool).swap.map (allMarks ι Z σ).symm (toBlocks ι Z)).fewSpikes (fun φ => ?_)
    ((hidesBit_block Z).unbiased_pi σ)
  rw [← ex_unif_equiv (allMarks ι Z σ).symm]
  simp only [columnCell_eq_planted, Law.ex_map, Law.ex_bind, Equiv.apply_symm_apply]
  exact (ex_planted fun m a => φ ((allMarks ι Z σ).symm m, toBlocks ι Z a)).symm

/-- **The cells of columns.** -/
theorem isCellSystem_columns
    (hε : ((Fintype.card ι).choose (k + 1) * (2 / Fintype.card Z : ℝ) ^ (k + 1)) ^ 2 ≤ ε) :
    IsCellSystem (columnCell (ι := ι) (Z := Z)) k ε where
  same_law σ τ := by
    rw [← law_equiv (Equiv.piCongrRight fun i => addToMasks fun _ => τ i ^^ σ i)]
    simp [columnCell, blockCell, addToMasks_apply]
  unbiased := (hidesBit_block Z).unbiased_pi
  few_spikes := fewSpikes_columns ι Z
  expands := (hidesBit_block Z).expandsInJuntas hε

/-- **Lemma 4.2.** A small set of columns is rarely dense in a cell. -/
theorem smallSetsStaySmall_columns (hZ : 2 ≤ Fintype.card Z) : SmallSetsStaySmall (columnCell (ι := ι) (Z := Z)) := by
  intro σ A
  rw [← ex_unif_equiv (allMarks ι Z σ).symm, ← pr_unif_equiv (toBlocks ι Z)]
  simp only [columnCell_eq_planted, Law.pr_map, Equiv.apply_symm_apply]
  exact planted_small (by rw [Fintype.card_prod]; nlinarith) _

end LSLowerBound
