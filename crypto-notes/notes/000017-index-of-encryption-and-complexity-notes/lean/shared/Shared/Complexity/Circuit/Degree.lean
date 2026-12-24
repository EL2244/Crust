import Shared.Complexity.Bits.Degree
import Shared.Complexity.Circuit.Boolean

/-! Circuits computing functions of bounded degree, and a single circuit evaluating every affine map. -/

noncomputable section

namespace Complexity

variable {α : Type} [Bits α] {d : ℕ} {f : α → F2}

/-- A function of bounded degree factors through the string of all bits, as a function with the same bound. -/
theorem DegLE.exists_comp_bits (h : DegLE f d) : ∃ F : (Idx α → F2) → F2, DegLE F d ∧ ∀ x, f x = F (bits x) := by
  induction h using DegLE.induction with
  | monomial T m hT =>
    have prod := DegLE.prod T fun i _ => DegLE.bit (α := Idx α → F2) (Sigma.mk i ())
    exact ⟨_, (prod.smul (DegLE.const (d := 0) m)).mono (by simpa using hT), fun _ => rfl⟩
  | zero => exact ⟨_, .const 0, fun _ => rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨F, hF, eF⟩ := hf
    obtain ⟨G, hG, eG⟩ := hg
    exact ⟨_, hF.add hG, fun x => congrArg₂ (· + ·) (eF x) (eG x)⟩

/-- The circuit that adds up the monomials. -/
theorem DegLE.hasCirc (h : DegLE f d) : HasCirc f ((len α + 1) ^ d * (d + 2)) := by
  classical
  obtain ⟨F, hF, eF⟩ := h.exists_comp_bits
  obtain ⟨c, ec⟩ := hF.exists_tuple
  have letter (o : Option (Idx α)) : IsProj fun x : α => o.elim 1 (bits x) := by
    cases o with
    | none => exact .const 1
    | some i => exact IsProj.id.bit i
  have := HasCirc.sum Finset.univ fun (T : Fin d → Option (Idx α)) _ =>
    ((IsProj.const (c T)).hasCirc (s := 0)).mul (HasCirc.prod Finset.univ fun l _ => (letter (T l)).hasCirc (s := 0))
  exact (this.congr fun x => (eF x).trans (ec _)).mono (by simp [card_idx])

/-- A single circuit evaluates every affine map, given its matrix. -/
theorem exists_affine_eval (α β : Type) [Bits α] [AddCommGroup β] [Bits β] [LinearBits β] :
    ∃ ev : (Idx β → Option (Idx α) → F2) × α → β, HasCirc ev (len β * (2 * len α + 1)) ∧
      ∀ f : α → β, IsAffine f → ∃ c, ∀ x, ev (c, x) = f x := by
  let row (j : Idx β) (p : (Idx β → Option (Idx α) → F2) × α) : F2 := affForm (p.1 j) (bits p.2)
  refine ⟨fun p => (bitsEquiv β).symm (row · p), .of_bits fun j => ?_, fun f hf => ?_⟩
  · simp only [bit_bitsEquiv_symm, row, affForm_eq]
    exact (HasCirc.add (IsProj.hasCirc (s := 0) (by fun_prop))
      (HasCirc.sum Finset.univ fun i _ => IsProj.op (· * ·) (by fun_prop) (by fun_prop))).mono
      (by simp [card_idx, mul_comm])
  · choose c e using fun j => IsAffine.exists_affForm (fun _ => hf j : IsAffine fun x => bit j (f x))
    exact ⟨c, fun x => (AddEquiv.symm_apply_eq _).2 (funext fun j => (e j x).symm)⟩

end Complexity
