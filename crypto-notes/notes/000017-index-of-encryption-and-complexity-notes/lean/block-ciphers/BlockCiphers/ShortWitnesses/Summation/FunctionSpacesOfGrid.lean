import BlockCiphers.ShortWitnesses.Summation.WalksOnMultilinearExtensions
import Foundations.Bits.Views

/-! The space `pointFns` is spanned by the functions of one value of the multilinear extension of a string. The
space `viewFns` is spanned by the functions of a walk and of four values of the extension of a final segment.
Products of four members of the first space lie in the second (`pow_le_viewFns`). -/

open scoped Classical

noncomputable section

namespace Pke.Kdm.Cube

variable {ν : ℕ} (K : BinField ν) (m : ℕ)

/-- The bit positions of a table of field elements whose entries are indexed by the cube. -/
abbrev Letter : Type := Idx ((Fin m → F2) → K)

variable {K m} in
/-- The table determined by its bits. -/
noncomputable abbrev word : (Letter K m → F2) ≃+ ((Fin m → F2) → K) := (bitsEquiv _).symm

/-- The space spanned by the functions of a single value of the multilinear extension. -/
noncomputable def pointFns : Submodule F2 ((Letter K m → F2) → F2) := fnsOf fun (c : Fin m → K) z => ev (word z) c

/-- A view: a walk, an index in the enumeration of the cube, and four points. -/
abbrev View : Type := ((Fin m → F2) × (Fin m → K)) × Fin (2 ^ m + 1) × (Fin 4 → Fin m → K)

/-- The values taken along a walk, together with four further values. -/
abbrev ViewVal : Type := (Fin (m + 1) → K) × (Fin 4 → K)

variable {K m}

/-- The values along the walk, together with the values at the four points of the extension of the part of the
word that starts at the given index. -/
noncomputable def View.val (κ : View K m) (z : Letter K m → F2) : ViewVal K m :=
  (walk (word z) κ.1.1 κ.1.2, fun l => ev (cut κ.2.1 (word z)) (κ.2.2 l))

open Classical in
/-- The indicator that a view takes a given value. -/
noncomputable def basic (z : Letter K m → F2) (u : View K m × ViewVal K m) : F2 := if u.1.val z = u.2 then 1 else 0

variable (K m) in
/-- The space spanned by the functions of a single view. -/
noncomputable abbrev viewFns : Submodule F2 ((Letter K m → F2) → F2) :=
  Submodule.span F2 (Set.range fun u z => basic z u)

theorem comp_ev_mem (φ : K → F2) (c : Fin m → K) : (fun z => φ (ev (word z) c)) ∈ pointFns K m :=
  comp_mem_fnsOf _ c φ

theorem coord_mem_pointFns (l : Letter K m) : (fun z => z l) ∈ pointFns K m := by
  convert comp_ev_mem (bit l.2) (embed K l.1) using 2 with z
  rw [ev_embed]
  exact (bit_bitsEquiv_symm l z).symm

theorem View.val_add (κ : View K m) (z z' : Letter K m → F2) : κ.val (z + z') = κ.val z + κ.val z' := by
  simp only [View.val, map_add, walk_add, cut_add, ev_add]
  rfl

theorem View.comp_val_mem (κ : View K m) (ψ : ViewVal K m → F2) : (fun z => ψ (κ.val z)) ∈ viewFns K m :=
  open Classical in fnsOf_le_span View.val (comp_mem_fnsOf _ κ ψ)

/-- The product of a function of a walk with a product of four point functions, the latter evaluated at a
shifted final part of the word. -/
theorem walk_mul_mem {Ξ : (Letter K m → F2) → F2} (hΞ : Ξ ∈ pointFns K m ^ 4) {t : ℕ} (ht : t ≤ 2 ^ m)
    (x : (Fin m → F2) → K) (ψ : (Fin (m + 1) → K) → F2) (Q : Fin m → F2) (c : Fin m → K) :
    (fun z => ψ (walk (word z) Q c) * Ξ (word.symm (cut t (word z) + x))) ∈ viewFns K m := by
  replace hΞ := fnsOf_pow_le _ 4 hΞ
  induction hΞ using Submodule.span_induction with
  | mem Ξ hΞ =>
    obtain ⟨⟨p, φ⟩, rfl⟩ := hΞ
    convert View.comp_val_mem ((Q, c), ⟨t, Nat.lt_succ_of_le ht⟩, p)
      (fun η => ψ η.1 * φ fun l => η.2 l + ev x (p l)) using 2 with z
    simp [View.val, ev_add]
  | zero => simpa only [Pi.zero_apply, mul_zero] using! Submodule.zero_mem _
  | add _ _ _ _ h h' => simpa only [Pi.add_apply, mul_add] using! Submodule.add_mem _ h h'
  | smul a _ _ h => simpa only [Pi.smul_apply, mul_smul_comm] using! Submodule.smul_mem _ a h

theorem pow_le_viewFns : pointFns K m ^ 4 ≤ viewFns K m :=
  fun Ξ hΞ => by simpa [cut_zero] using walk_mul_mem hΞ (Nat.zero_le _) 0 1 0 0

end Pke.Kdm.Cube
