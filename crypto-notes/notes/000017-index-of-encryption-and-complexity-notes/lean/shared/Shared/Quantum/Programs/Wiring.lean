import Shared.Quantum.Programs.Register

/-! # Regrouping registers costs nothing -/

noncomputable section
namespace Shared.Quantum
open Complexity
variable {α β γ δ ι κ : Type} [Bits α] [Bits β] [Bits γ] [Bits δ] [Finite ι] [Finite κ]

theorem IsWiring.refl : IsWiring (Equiv.refl α) := ⟨.refl _, fun _ _ => rfl⟩

theorem IsWiring.symm {e : α ≃ β} : IsWiring e → IsWiring e.symm
  | ⟨w, h⟩ => ⟨w.symm, fun i b => by simpa using (h (w.symm i) (e.symm b)).symm⟩

theorem IsWiring.trans {e : α ≃ β} {f : β ≃ γ} : IsWiring e → IsWiring f → IsWiring (e.trans f)
  | ⟨w, h⟩, ⟨w', h'⟩ => ⟨w.trans w', fun i a => (h' _ _).trans (h i a)⟩

theorem IsWiring.prod {e : α ≃ β} {f : γ ≃ δ} : IsWiring e → IsWiring f → IsWiring (e.prodCongr f)
  | ⟨w, h⟩, ⟨w', h'⟩ => ⟨w.sumCongr w', fun | .inl i, a => h i a.1 | .inr i, a => h' i a.2⟩

theorem IsWiring.comm : IsWiring (Equiv.prodComm α β) :=
  ⟨Equiv.sumComm _ _, by rintro (i | i) a <;> rfl⟩

theorem IsWiring.assoc : IsWiring (Equiv.prodAssoc α β γ) :=
  ⟨Equiv.sumAssoc _ _ _, by rintro ((i | i) | i) a <;> rfl⟩

/-- Appends an empty register. -/
theorem IsWiring.withUnit : IsWiring (β := α × Unit) (Equiv.prodPUnit α).symm :=
  ⟨⟨.inl, Sum.elim id Empty.elim, fun _ => rfl, fun | .inl _ => rfl⟩, fun _ _ => rfl⟩

/-- An array of pairs is a pair of arrays. -/
theorem IsWiring.unzip : IsWiring (Equiv.arrowProdEquivProdArrow ι (fun _ => α) fun _ => β) :=
  ⟨⟨fun | ⟨i, .inl j⟩ => .inl ⟨i, j⟩ | ⟨i, .inr j⟩ => .inr ⟨i, j⟩,
    fun | .inl ⟨i, j⟩ => ⟨i, .inl j⟩ | .inr ⟨i, j⟩ => ⟨i, .inr j⟩,
    by rintro ⟨i, j | j⟩ <;> rfl, by rintro (_ | _) <;> rfl⟩, by rintro ⟨i, j | j⟩ a <;> rfl⟩

/-- Cuts an array in two. -/
theorem IsWiring.cut : IsWiring (Equiv.sumArrowEquivProdArrow ι κ α) :=
  ⟨⟨fun | ⟨.inl i, j⟩ => .inl ⟨i, j⟩ | ⟨.inr i, j⟩ => .inr ⟨i, j⟩,
    fun | .inl ⟨i, j⟩ => ⟨.inl i, j⟩ | .inr ⟨i, j⟩ => ⟨.inr i, j⟩,
    by rintro ⟨i | i, j⟩ <;> rfl, by rintro (_ | _) <;> rfl⟩, by rintro ⟨i | i, j⟩ a <;> rfl⟩

/-- Cuts an array into rows. -/
theorem IsWiring.rows : IsWiring (Equiv.curry ι κ α) :=
  ⟨⟨fun p => ⟨p.1.1, p.1.2, p.2⟩, fun p => ⟨(p.1, p.2.1), p.2.2⟩, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩

/-- Renumbers an array. -/
theorem IsWiring.renumber (e : κ ≃ ι) : IsWiring (e.symm.arrowCongr (.refl α)) :=
  ⟨⟨fun p => ⟨e.symm p.1, p.2⟩, fun p => ⟨e p.1, p.2⟩,
    fun p => congrArg (Sigma.mk (β := fun _ => Idx α) · p.2) (e.apply_symm_apply _),
    fun p => congrArg (Sigma.mk (β := fun _ => Idx α) · p.2) (e.symm_apply_apply _)⟩,
    fun p a => congrArg (fun i => bit p.2 (a i)) (e.apply_symm_apply _)⟩

/-- Takes the first register off an array. -/
theorem IsWiring.uncons {n : ℕ} : IsWiring (Fin.consEquiv fun _ : Fin (n + 1) => α).symm :=
  ⟨⟨fun p => Fin.cases (.inl p.2) (fun i => .inr ⟨i, p.2⟩) p.1, fun | .inl j => ⟨0, j⟩ | .inr ⟨i, j⟩ => ⟨i.succ, j⟩,
    fun ⟨i, j⟩ => by cases i using Fin.cases <;> rfl, by rintro (_ | _) <;> rfl⟩, fun ⟨i, j⟩ a => by cases i using Fin.cases <;> rfl⟩

/-- Exchanges the middle two of four registers. -/
theorem IsWiring.exchange : IsWiring (Equiv.prodProdProdComm α β γ δ) :=
  assoc.trans ((refl.prod (assoc.symm.trans ((comm.prod refl).trans assoc))).trans assoc.symm)

/-- An array of empty registers is empty. -/
theorem IsWiring.units : IsWiring (α := Unit) (β := ι → Unit) ⟨fun _ _ => (), fun _ => (), fun _ => rfl, fun _ => rfl⟩ :=
  ⟨⟨Empty.elim, (Empty.elim ·.2), (Empty.elim ·), (Empty.elim ·.2)⟩, (Empty.elim ·)⟩

end Shared.Quantum
