import LevelRows
import UnpinnedLevels.CubeRootLevels
/-! The rows of rows_ok give the count of rs_cube, the first eleven are the levels of the four shapes, and the bad set is not empty: at the first level of Pool it can hold n - A + 1 challenges. -/
open Finset Classical
namespace Cube
theorem rows_count {F I X : Type} [Field F] [Fintype X] {pt : X → F} (inj : Function.Injective pt) {r : Lv} (m : r ∈ rows) (n : Fintype.card X = r.n)
    (u v : X → I → F) (Z : Finset F) (h : ∀ z ∈ Z, Bad (RS I pt r.D) u v r.A z) : #Z ≤ r.E := rs_cube inj n (rows_ok.2 r m).1 u v Z h
theorem rows_levels : (rows.take 11).map (fun r => (r.n, r.D + 1)) = (levels.take 11).map (fun x => (x.1, x.2.1)) := by decide +kernel
theorem targets : rows.map (·.T) = List.replicate 11 132 ++ List.replicate 3 160 ++ List.replicate 3 140 := by decide +kernel

/-- Each spoiled position makes one challenge bad, in any linear code whose nonzero words have at most D zeros. -/
theorem spoiled {F X : Type} [Field F] [Fintype X] (C : Submodule F (X → F)) {D A : ℕ} (hD : ∀ c ∈ C, c ≠ 0 → #{x | c x = 0} ≤ D) (hA : D + 2 ≤ A)
    (U : Finset X) (hU : #U + A = Fintype.card X + 1) (ζ : X → F) {i : X} (hi : i ∈ U) :
    Bad C (fun j => if j ∈ U then -ζ j else 0) (fun j => if j ∈ U then 1 else 0) A (ζ i) := by
  have c : #(univ \ U) + 1 = A := by rw [card_univ_diff]; have := card_le_univ U; omega
  refine ⟨0, C.zero_mem, insert i (univ \ U), by rw [card_insert_of_notMem (by simp [hi]), c], fun j hj => ?_, fun ⟨f, _, g, hg, h⟩ => ?_⟩
  · rcases mem_insert.1 hj with rfl | hj
    · simp [hi]
    · simp [(mem_sdiff.1 hj).2]
  · have e : g i = 1 := by simpa [hi] using (h i (mem_insert_self ..)).2
    have := (card_le_card (s := univ \ U) fun j hj => mem_filter.2 ⟨mem_univ _, by simpa [(mem_sdiff.1 hj).2] using (h j (mem_insert_of_mem hj)).2⟩).trans
      (hD g hg fun z => by simp [z] at e)
    omega
#print axioms rows_count
#print axioms spoiled
end Cube
