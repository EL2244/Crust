import ShiftConjugacy.CommonLimit.Walk.Cutting
import ShiftConjugacy.PolynomialGraphs.PeriodicPoints
/-!
# Gaussian elimination through frames

If the paths of a graph converge, safe row operations make it diagonal. Each of them pushes the edges from one vertex to
another off to infinity, by gluing them to all the loops that can follow. These are the pivots of Lemma 8.4, by rows
only. The column of a chosen vertex is cleared last, so that its loops in the end are all the first returns to it.
-/
namespace ShiftConjugacy.Walks
open PowerSeries Matrix Finset Filter
variable [Radius] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {c : ℝ} {i j o : ι}
  {W U : SeriesMatrix ι} {z : Series}

theorem frame_pad (h : Frame W) (f : ι ↪ κ) : Frame (pad f W) :=
  ⟨h.mem.pad f, one_sub_pad_all (p := (0 ≤ ·)) le_rfl h.nonneg f, h.acyclic.pad f,
    by rw [pad_inv h.acyclic.unit]; exact h.inv.pad f⟩

/-- `U` is a stage in the elimination of `W`. It is a frame that safe steps reach, however many isolated vertices are
added, and it has the same periodic points, and the same paths from `o` to `o`. -/
structure Elimination (c : ℝ) (o : ι) (W U : SeriesMatrix ι) : Prop where
  frame : Frame U
  pos : ∀ i j, Pos ((1 - U) i j)
  walk : ∀ s, SafeWalk c (pad (.inl : ι ↪ ι ⊕ Fin s) W) (pad .inl U)
  det : U.det = W.det
  periodicPoints : periodicPoints U = periodicPoints W
  returns : U⁻¹ o o = W⁻¹ o o

namespace Elimination

theorem start (h : Plain W) (paths : MatrixIn 𝒪 W⁻¹) : Elimination c o W W :=
  ⟨⟨h.polys.to𝒪, h.nonneg, h.acyclic, paths⟩, fun i j => ⟨h.nonneg i j, h.const i j⟩, fun _ => .refl, rfl, rfl, rfl⟩

/-- The paths that circle at a vertex converge, because they are among all the paths. -/
theorem loop (h : Elimination c o W U) (j : ι) : Loop ((1 - U) j j) := by
  have loops := h.pos j j
  refine ⟨loops, mem_𝒪_of_le (h.frame.inv j j) (geomSeries_nonneg loops.nonneg) ?_⟩
  have loopFirst : (1 - U) j j * U⁻¹ j j ≤ ((1 - U) * U⁻¹) j j :=
    le_dot (h.frame.nonneg j) (fun l => h.frame.acyclic.inv_nonneg h.frame.nonneg l j) j
  rw [sub_mul, one_mul, h.frame.acyclic.mul_inv, Matrix.sub_apply U⁻¹, one_apply_eq] at loopFirst
  refine sub_nonneg.1 ((mul_nonneg (geomSeries_nonneg loops.nonneg) (sub_nonneg.2 loopFirst)).trans_eq ?_)
  linear_combination U⁻¹ j j * mul_geomSeries loops.const

theorem pivot_inverse (h : Elimination c o W U) (j : ι) : U j j * geomSeries ((1 - U) j j) = 1 := by
  simpa using mul_geomSeries (h.pos j j).const

/-- A row operation that leaves a graph gives the next stage. It changes only the paths that end at `j` after a visit to
`i`, so if `j` is the chosen vertex, we ask that no edge lead to `i` from elsewhere. -/
theorem letter (hc : 0 < c) (h : Elimination c o W U) (hij : i ≠ j) (hz : z ∈ 𝒪)
    (graph : ∀ k l, Pos ((1 - 𝐞 i j z * U) k l)) (unreached : o = j → ∀ k, k ≠ i → U k i = 0) :
    Elimination c o W (𝐞 i j z * U) := by
  have frame := (frame_step hc h.frame hij hz
    ⟨fun k l => (graph k l).nonneg, acyclic_of_const fun k l => (graph k l).const⟩ rfl).1
  have word : Word 𝒪 (𝐞 i j z) := .letter hij hz
  refine ⟨frame, graph, fun s => ?_, ?_, ?_, ?_⟩
  · exact (h.walk s).step ⟨(Function.Embedding.inl : ι ↪ ι ⊕ Fin s).injective.ne hij, by rw [pad_mul, pad_letter],
      (frame_pad h.frame _).safe (frame_pad frame _) hz hc⟩
  · rw [det_mul, word.det, one_mul, h.det]
  · rw [periodicPoints_mul word.unit h.frame.acyclic.unit, word.periodicPoints_eq, zero_add, h.periodicPoints]
  · rw [Matrix.mul_inv_rev, letter_inv hij, mul_letter_apply, ← h.returns]
    split_ifs with chosen
    · have none : (U⁻¹ * U) o i = 0 := by rw [h.frame.acyclic.inv_mul, chosen, one_apply_ne hij.symm]
      rw [Matrix.mul_apply, Fintype.sum_eq_single i fun k hk => by rw [unreached chosen k hk, mul_zero]] at none
      linear_combination z * U⁻¹ o i * h.pivot_inverse i - z * geomSeries ((1 - U) i i) * none
    · exact add_zero _

/-- The edges from `i` to `j` are pushed off to infinity. They are replaced by edges to the successors of `j`. -/
theorem clear_entry (hc : 0 < c) (h : Elimination c o W U) (hij : i ≠ j) (unreached : o = j → ∀ k, k ≠ i → U k i = 0) :
    ∃ U', Elimination c o W U' ∧ U' i j = 0 ∧ ∀ k m, k ≠ i ∨ U j m = 0 → U' k m = U k m := by
  obtain ⟨z, pos, mem, cleared⟩ : ∃ z, Pos z ∧ z ∈ 𝒪 ∧ (𝐞 i j z * U) i j = 0 := by
    refine ⟨(1 - U) i j * geomSeries ((1 - U) j j), (h.pos i j).mul (geomSeries_nonneg (h.pos j j).nonneg),
      mul_mem (MatrixIn.one.sub h.frame.mem i j) (h.loop j).star, ?_⟩
    rw [letter_mul_apply, ite_eq_left rfl, Matrix.sub_apply 1 U i j, one_apply_ne hij]
    linear_combination -U i j * h.pivot_inverse j
  refine ⟨_, h.letter hc hij mem (fun k l => ?_) unreached, cleared,
    by rintro k m (h | h) <;> simp [letter_mul_apply, h]⟩
  by_cases hk : k = i
  · by_cases hl : j = l
    · rw [hk, ← hl, Matrix.sub_apply, cleared, one_apply_ne hij, sub_zero]; exact pos_zero
    convert (h.pos k l).add (pos.mul (h.pos j l).nonneg) using 1
    simp only [Matrix.sub_apply, letter_mul_apply, ite_eq_left hk, one_apply_ne hl]; ring
  · simpa [letter_mul_apply, hk] using h.pos k l

end Elimination

/-- One more column is cleared, entry by entry, and the columns in `s` stay clear. -/
theorem clear_column (hc : 0 < c) {s : Finset ι} (new : j ∉ s) (last : o = j → ∀ i, i ≠ j → i ∈ s)
    (before : ∃ U, Elimination c o W U ∧ ∀ k m, k ≠ m → m ∈ s → U k m = 0) :
    ∃ U, Elimination c o W U ∧ ∀ k m, k ≠ m → m ∈ insert j s → U k m = 0 := by
  suffices ∀ rows : Finset ι, ∃ U, Elimination c o W U ∧ ∀ k m, k ≠ m → m = j ∧ k ∈ rows ∨ m ∈ s → U k m = 0 by
    simpa using this univ
  intro rows
  induction rows using Finset.induction_on with
  | empty => simpa using before
  | insert i rows hi ih =>
    obtain ⟨U, stage, zero⟩ := ih
    simp only [Finset.mem_insert]
    by_cases hij : i = j
    · exact ⟨U, stage, fun k m ne _ => zero k m ne (by clear before zero; grind)⟩
    obtain ⟨U', next, cleared, same⟩ := stage.clear_entry hc hij fun e k hk => zero k i hk (.inr (last e i hij))
    refine ⟨U', next, ?_⟩
    rintro k m ne (⟨rfl, rfl | mem⟩ | mem)
    · exact cleared
    · rw [same k m (.inl (by rintro rfl; exact hi mem)), zero k m ne (.inl ⟨rfl, mem⟩)]
    · rw [same k m (.inr (zero j m (by rintro rfl; exact new mem) (.inr mem))), zero k m ne (.inr mem)]

/-- **Safe row operations make a convergent graph diagonal.** -/
theorem diagonal_form (hc : 0 < c) (h : Plain W) (paths : MatrixIn 𝒪 W⁻¹) (o : ι) :
    ∃ x, (∀ i, Loop (x i)) ∧ Elimination c o W (diagonalGraph x) := by
  have others (s : Finset ι) : o ∉ s → ∃ U, Elimination c o W U ∧ ∀ k m, k ≠ m → m ∈ s → U k m = 0 := by
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨W, .start h paths, by simp⟩
    | insert j s new ih =>
      rw [Finset.mem_insert, not_or]
      exact fun ho => clear_column hc new (fun e => absurd e ho.1) (ih ho.2)
  obtain ⟨U, stage, zero⟩ := clear_column (j := o) hc (by simp) (by simp) (others (univ.erase o) (by simp))
  refine ⟨_, stage.loop, ?_⟩
  convert stage using 1
  refine Matrix.ext fun i j => ?_
  rw [diagonalGraph, diagonal_apply]; split_ifs with h
  · simp [h]
  · exact (zero i j h (by simp [em])).symm

end ShiftConjugacy.Walks
