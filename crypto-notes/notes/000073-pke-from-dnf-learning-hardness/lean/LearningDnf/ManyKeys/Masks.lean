import LearningDnf.ManyKeys.Blur
import LearningDnf.ManyKeys.Shares
import LearningDnf.ManyKeys.Spaces

/-! # Masks for the high degrees

The lookups of the garbled circuit still depend on the hidden point, and they are covered by masks (Step 3 of the paper
and the second half of Step 4). There is one mask for each position k in a view. Up to lower terms, it is a polynomial of
degree T in the view whose coefficients are pads, and the address of a pad includes the bits of the view from k on. The
lower terms have degree T - 1, so they are covered by mask k + 1, and those of the last mask by a uniform polynomial.

Unlike in the paper, a mask does not depend on what it covers. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace LearningDnf.ManyKeys
open Pke Finset

/-- A pad of a mask belongs to blocks y, a view, a monomial in the bits of the view, and a value of its tail. -/
abbrev Slot (T f ν : ℕ) (View : Type) : Type := Blocks T f × View × (Fin T → Option (Fin ν)) × V ν

variable {T f μ ν C L L' ℓ : ℕ} {Piece κ Var View M : Type} [Fintype Piece] [Fintype View]
  (view : Blocks T f → View → (Var → F2) → V ν)

/-- Mask k at the point X in the column α = (y, y', m), computed from the table of its sample and from the labels U. -/
def mask (k : ℕ) (table : Slot T f ν View × M → Blocks T f → Piece → V μ → F2) (U : Labels T f μ C Piece (Slot T f ν View) M)
    (α : Blocks T f × Blocks T f × M) (X : Var → F2) : F2 :=
  ∑ v, ∑ I, padAt table U ((α.1, v, I, tail k (view α.1 v X)), α.2.2) α.2.1

variable [Fintype Var] [Fintype M]

/-- The functions that the new generator publishes: polynomials of degree T plus lookups at the views. -/
def published (M : Type) : Submodule F2 (Tables (Blocks T f × Blocks T f × M) Var) :=
  low _ Var T ⊔ lookups (fun α : Blocks T f × Blocks T f × M => view α.1) 0 0

/-- **The masks and a uniform polynomial together look uniform among all published functions.** At the point X, mask k
uses the labels K k + offset X. The labels K may depend on the samples in any way, since they only affect the lower
terms. -/
theorem masks_hide [NeZero T] (G : SplitGenerator T f μ C Piece κ (Slot T f ν View × M) L')
    (affine : ∀ y v, IsAffine (view y v))
    (short : len (Slot T f ν View × M → Blocks T f → F2) + 1 ≤ 2 ^ ℓ) (few : ν ≤ 2 ^ ℓ) (le : L + 2 * ℓ + 2 ≤ L') :
    ∃ offset : G.Ω → (Var → F2) → Labels T f μ C Piece (Slot T f ν View) M,
      ∀ K : Fin ν → G.Ω → Labels T f μ C Piece (Slot T f ν View) M,
      let masks (ω : Fin ν → G.Ω) : Tables (Blocks T f × Blocks T f × M) Var :=
        ∑ k : Fin ν, fun α X => mask view k (G.table (ω k)) (K k (ω k) + offset (ω k) X) α X
      (∀ ω, masks ω ∈ published view M) ∧
        Alike L (blur (low _ Var T) (fun ω k => G.table (ω k)) masks)
          (blur (published view M) (fun ω k => G.table (ω k)) masks) := by
  choose offset lower degree leading using exists_offset G
  let selectors (X : Var → F2) (s : Slot T f ν View) : V T := fun j => (s.2.2.1 j).elim 1 (view s.1 s.2.1 X)
  refine ⟨fun ω X => offset ω (selectors X), fun K => ?_⟩
  let 𝒲 := lookups fun α : Blocks T f × Blocks T f × M => view α.1
  let R (k : Fin ν) (ω : G.Ω) : Tables (Blocks T f × Blocks T f × M) Var :=
    fun α X => mask view k (G.table ω) (K k ω + offset ω (selectors X)) α X
  -- The top degree of mask k, with the pads p.
  let top (k : ℕ) (p : Slot T f ν View × M → Blocks T f → F2) : Tables (Blocks T f × Blocks T f × M) Var :=
    fun α X => ∑ v, ∑ I, monVal I (view α.1 v X) * p ((α.1, v, I, tail k (view α.1 v X)), α.2.2) α.2.1
  have top_mem (k p) : top k p ∈ 𝒲 T k := ⟨fun α v u c => ∑ I, monVal I c * p ((α.1, v, I, u), α.2.2) α.2.1,
    fun α v u => DegLE.sum _ fun I _ => (degLE_monVal I).mul (e := 0) (DegLE.const _), fun _ _ => rfl⟩
  have top_hides (k : Fin ν) : Hides (L + ℓ) (𝒲 T k) G.table fun ω => top k (G.pad ω) := by
    rintro Δ ⟨g, degree, eq⟩
    choose coefficient expand using fun α v u => (degree α v u).exists_tuple
    have hidden := Alike.process (L := L + ℓ) (G.hides fun a y' => coefficient (a.1.1, y', a.2) a.1.2.1 a.1.2.2.2 a.1.2.2.1)
      (f := fun D => (D.1, top k D.2)) (.prodMk IsProj.id.fst.localCirc
        (((IsAffine.localCirc (f := top k) (by simp only [top]; fun_prop)).mono short).comp_proj IsProj.id.snd)) (by omega)
    rw [law_map, law_map] at hidden
    refine (law_congr fun ω => congrArg (Prod.mk _) (funext₂ fun α X => ?_)).subst (motive := fun μ => Alike _ μ _) hidden
    simp only [top, Pi.add_apply, eq, expand, mul_add, sum_add_distrib, mul_comm (coefficient _ _ _ _)]
  have lower_mem (k : Fin ν) (ω) : R k ω - top k (G.pad ω) ∈ 𝒲 T (k + 1) := by
    have next := lookups_le_succ (view := fun α : Blocks T f × Blocks T f × M => view α.1) (d := T - 1) k
    rw [Nat.sub_add_cancel (Nat.pos_of_neZero T)] at next
    refine next ⟨fun α v u c => ∑ I, lower ω (K k ω) ((α.1, v, I, u), α.2.2) α.2.1 fun j => (I j).elim 1 c,
      fun α v u => DegLE.sum _ fun I _ => (degree _ _ _ _).comp_affine (by fun_prop), fun α X => ?_⟩
    simp only [R, top, mask, Pi.sub_apply, leading, sum_add_distrib]
    exact add_sub_cancel_left ..
  have at_position (k : ℕ) (le : k ≤ ν) : 𝒲 T k ≤ low _ Var T ⊔ ⨆ (j : Fin ν) (_ : j.1 = k), 𝒲 T j := by
    rcases le.lt_or_eq with lt | rfl
    · exact le_sup_of_le_right (le_iSup₂_of_le (⟨k, lt⟩ : Fin ν) rfl le_rfl)
    · exact le_sup_of_le_left (lookups_le_low fun α => affine α.1)
  have everything : low _ Var T ⊔ ⨆ k : Fin ν, 𝒲 T k = published view M :=
    le_antisymm (sup_le_sup_left (iSup_le fun k => lookups_le_zero) _) <| sup_le le_sup_left <|
      lookups_le_zero.trans <| (at_position 0 ν.zero_le).trans <|
        sup_le_sup_left (iSup₂_le fun j _ => le_iSup (fun j : Fin ν => 𝒲 T j) j) _
  constructor
  · refine fun ω => Submodule.mem_sup_right (Submodule.sum_mem _ fun k _ => ?_)
    simpa only [sub_add_cancel] using
      (𝒲 0 0).add_mem (lookups_le_zero (lower_mem k (ω k))) (lookups_le_zero (top_mem k (G.pad (ω k))))
  · rw [← everything]
    refine blur_triangular (fun k : Fin ν => ν - k) (R := R) top_hides (fun k ω => ?_) (by simpa using few) le_rfl
    have next : 𝒲 T (k + 1) ≤ low _ Var T ⊔ ⨆ (j : Fin ν) (_ : ν - j < ν - k), 𝒲 T j :=
      (at_position (k + 1) k.2).trans (sup_le_sup_left (biSup_mono fun j _ => by omega) _)
    exact next (lower_mem k ω)

end LearningDnf.ManyKeys
