import Shared.Complexity.Bits.Projection

/-! Renamings of bit positions; elements specified through their bits. -/

noncomputable section

namespace Complexity

/-- A renaming of bit positions: a length-preserving bijection that is a projection in each direction. -/
structure IsRenaming {α β : Type} [Bits α] [Bits β] (e : α ≃ β) : Prop where
  proj : IsProj e
  proj_symm : IsProj e.symm
  len_eq : len β = len α

theorem IsRenaming.refl (α : Type) [Bits α] : IsRenaming (Equiv.refl α) := ⟨IsProj.id, IsProj.id, rfl⟩

theorem IsRenaming.symm {α β : Type} [Bits α] [Bits β] {e : α ≃ β} (he : IsRenaming e) : IsRenaming e.symm :=
  ⟨he.proj_symm, he.proj, he.len_eq.symm⟩

theorem IsRenaming.prodCongr {α β α' β' : Type} [Bits α] [Bits β] [Bits α'] [Bits β'] {e : α ≃ α'} {f : β ≃ β'}
    (he : IsRenaming e) (hf : IsRenaming f) : IsRenaming (e.prodCongr f) :=
  ⟨(he.proj.comp IsProj.id.fst).prodMk (hf.proj.comp IsProj.id.snd),
    (he.proj_symm.comp IsProj.id.fst).prodMk (hf.proj_symm.comp IsProj.id.snd), by simp [he.len_eq, hf.len_eq]⟩

/-- A renaming onto a space of bit strings sends zero to zero, since none of its output bits is constant. -/
theorem IsRenaming.map_zero {α β : Type} [Bits α] [Bits β] [AddCommGroup α] [AddCommGroup β] [LinearBits α]
    [LinearBits β] {e : α ≃ β} (he : IsRenaming e) : e 0 = 0 := by
  refine Faithful.inj (funext fun j => ?_)
  change bit j (e 0) = bit j (0 : β)
  rcases he.proj j with ⟨i, hi⟩ | ⟨c, hc⟩
  · rw [← congrFun hi 0, bit_zero, bit_zero]
  · have e0 : c = bit j (e (e.symm 0)) := congrFun hc (e.symm 0)
    rw [← congrFun hc 0, ← e.apply_symm_apply 0, ← e0]

theorem IsRenaming.map_add {α β : Type} [Bits α] [Bits β] [AddCommGroup α] [AddCommGroup β] [LinearBits α]
    [LinearBits β] {e : α ≃ β} (he : IsRenaming e) (x y : α) : e (x + y) = e x + e y := by
  refine Faithful.inj (funext fun j => ?_)
  change bit j (e (x + y)) = bit j (e x + e y)
  rw [LinearBits.bit_add]
  rcases he.proj j with ⟨i, hi⟩ | ⟨c, hc⟩
  · simp only [← congrFun hi, LinearBits.bit_add]
  · obtain rfl : c = 0 := (congrFun hc 0).trans (by rw [he.map_zero, bit_zero])
    simp only [← congrFun hc, add_zero]

variable {R : Type} [Bits R] [AddCommGroup R] [LinearBits R]

/-- The element whose bits are the prescribed ones. -/
noncomputable def ofBits (R : Type) [Bits R] [AddCommGroup R] [LinearBits R] {I : Type} (e : Idx R → I) (x : I → F2) :
    R := (bitsEquiv R).symm fun i => x (e i)

theorem bit_ofBits {I : Type} (e : Idx R → I) (x : I → F2) (j : Idx R) : bit j (ofBits R e x) = x (e j) :=
  bit_bitsEquiv_symm j _

theorem isProj_ofBits {I : Type} [Finite I] (e : Idx R → I) : IsProj (ofBits R e) := fun j => by
  simp only [bit_ofBits]
  exact IsProj.apply (δ := fun _ => F2) (e j) ()

/-- The bits of an element, listed according to a numbering of the positions. -/
noncomputable def numberBits (n : Idx R ≃ Fin (len R)) : R ≃ (Fin (len R) → F2) :=
  (bitsEquiv R).toEquiv.trans (n.arrowCongr (.refl _))

theorem isRenaming_numberBits (n : Idx R ≃ Fin (len R)) : IsRenaming (numberBits n) :=
  ⟨fun j => bit_mem_inputs (n.symm j.1), isProj_ofBits n, by simp⟩

/-- Every space of bit strings admits a numbering of its bit positions. -/
theorem exists_isRenaming (α : Type) [AddCommGroup α] [Bits α] [LinearBits α] :
    ∃ e : α ≃ (Fin (len α) → F2), IsRenaming e := ⟨_, isRenaming_numberBits (Finite.equivFin _)⟩

end Complexity
