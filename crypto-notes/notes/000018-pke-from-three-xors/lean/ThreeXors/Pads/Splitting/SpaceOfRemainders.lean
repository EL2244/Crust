import ThreeXors.Pads.Splitting.SplittingEqualityIndicator
import ThreeXors.ThinTables.Tables.BlindTables
import Foundations.Circuit.ClassW

/-! # The space of leftovers

The notation of Section 18.4: unions of columns of a partitioned set (`columns`), the space of leftovers (`thin`), and
the index set of the products in Theorem 18.17 (`Index`). Despite its name, `thin` is not one of the public thin
codes. -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Node

open Finset

variable {X : Type}

/-- The indices of the products in Theorem 18.17: one of `h` levels of copies, and a product of Lemma 18.18. -/
abbrev Index (g h : ℕ) : Type := Fin h × Split g

theorem card_index_le (g h : ℕ) : Fintype.card (Index g h) ≤ h * 2 ^ g := by
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (card_split_le g)

/-- The paper's G(T): the coordinates of `G` whose column belongs to `T`. -/
def columns {K : ℕ} (G : Finset X) (col : X → Fin K) (T : Finset (Fin K)) : Finset X := {c ∈ G | col c ∈ T}

/-- The space of leftovers. It is spanned by the tables that are blind to `D` and to `t` columns of one of the
partitioned sets `G i`. For `D = ∅` it is the sum of the paper's spaces Thin(Gᵢ). -/
def thin [DecidableEq X] {ι : Type} {K : ι → ℕ} (D : Finset X) (G : ι → Finset X) (col : ∀ i, X → Fin (K i))
    (t : ℕ) : Submodule F2 (Table X) :=
  ⨆ (i : ι) (T : Finset (Fin (K i))) (_ : #T = t), Bl (D ∪ columns (G i) (col i) T)

/-- A table that is blind to `t` columns of one set is a leftover. -/
theorem mem_thin [DecidableEq X] {ι : Type} {K : ι → ℕ} {G : ι → Finset X} {col : ∀ i, X → Fin (K i)} {t : ℕ}
    {w : Table X} (i : ι) {T : Finset (Fin (K i))} (hT : #T = t) (hw : w ∈ Bl (columns (G i) (col i) T)) :
    w ∈ thin ∅ G col t :=
  Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem T (Submodule.mem_iSup_of_mem hT (by rwa [empty_union])))

/-- Setting the coordinates in `D` to zero makes every summand of a leftover blind to `D` as well. -/
theorem comp_zeroOn_mem_thin [DecidableEq X] {ι : Type} {K : ι → ℕ} {G : ι → Finset X} {col : ∀ i, X → Fin (K i)}
    {t : ℕ} {w : Table X} (hw : w ∈ thin ∅ G col t) (D : Finset X) : (fun x => w (zeroOn D x)) ∈ thin D G col t := by
  have : thin ∅ G col t ≤ (thin D G col t).comap (LinearMap.funLeft F2 F2 (zeroOn D)) :=
    iSup_le fun i => iSup₂_le fun T hT w hw => Submodule.mem_iSup_of_mem i <| Submodule.mem_iSup_of_mem T <|
      Submodule.mem_iSup_of_mem hT (Bl.comp_zeroOn (by rwa [empty_union] at hw) D)
  exact this hw

end Pke.Keys.Node
