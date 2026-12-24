import PartitionRank.Forms.Products
import PartitionRank.Multilinear.Maps

/-!
# A `k`-linear form is a `(k - 1)`-linear map (Section 3)

`T.curryRight` reads the form `T` as a map into the dual of its last argument. This map has the same analytic rank, and
it needs no fewer products.
-/

namespace PartitionRank

open Function Finset

variable {K : Type} [Field K] {d : ℕ} {V : Fin (d + 1) → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

theorem compl_image_castSucc (S : Finset (Fin d)) :
    (S.image Fin.castSucc)ᶜ = Sᶜ.image Fin.castSucc ∪ {Fin.last d} := by
  ext i
  induction i using Fin.lastCases <;> simp

/-- A product of maps gives a product of forms. -/
theorem isProduct_uncurry {P} (h : P ∈ Map.products K (fun i : Fin d => V i.castSucc) (V (.last d) →ₗ[K] K)) :
    IsProduct fun x : ∀ i, V i => P (Fin.init x) (x (.last d)) := by
  obtain ⟨S, a, b, hS, ha, hb, eq⟩ := h
  refine isProduct_iff.2
    ⟨_, _, fun x => b (Fin.init x) (x (.last d)), hS.image _, ⟨.last d, by simp⟩, ha.init, ?_, by simp [eq]⟩
  rw [compl_image_castSucc]
  exact hb.init.bilinear (.argument (Fin.last d)) (by simp) .id

variable [∀ i, Fintype (V i)] (T : MultilinearMap K V K)

theorem isSumOfProducts_prank_curryRight [NeZero d] : IsSumOfProducts T (Map.prank T.curryRight) := by
  simpa [isSumOfProducts_iff] using map_mem_nsmul (Q := {Q | IsProduct Q}) (Map.mem_prank_nsmul T.curryRight)
    (fun P (x : ∀ i, V i) => P (Fin.init x) (x (.last d))) (fun _ _ => rfl) fun _ => isProduct_uncurry

theorem prank_le_prank_curryRight [NeZero d] : prank T ≤ Map.prank T.curryRight :=
  (isSumOfProducts_prank_curryRight T).prank_le

theorem arank_curryRight [Fintype K] : Map.arank T.curryRight = arank T := by
  have uniform : law (Fin.init : (∀ i, V i) → _) = unif _ :=
    law_of_surjective (.mk' (Fin.init (α := V)) fun _ _ => rfl) fun y => ⟨Fin.snoc y 0, Fin.init_snoc ..⟩
  rw [arank, bias_eq_pr T (.last d), Map.arank, ← pr_unif_comp uniform]
  refine congrArg (-Real.logb _ ·) (Law.pr_congr _ fun x => ?_)
  induction x using Fin.snocCases
  simp [LinearMap.ext_iff, Fin.update_snoc_last]

end PartitionRank
