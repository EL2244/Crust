import MappingClasses.Pieces.Cut

/-!
# Restricting a class to the pieces

A class that takes one curve system to another takes pieces to pieces. Its restrictions are well defined as classes, and
compatible with products.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Cut

variable {T T' T'' : Triangulation} {R R' R'' : Set (Perm Cusp)} {C : Cut T R} {C' : Cut T' R'} {C'' : Cut T'' R''}
  {φ ψ g h δ : Perm Cusp} {i : Fin C.count} {j j' : Fin C'.count} {k : Fin C''.count}

/-- A class that takes one system to another can be restricted to every piece. -/
theorem exists_restricts (C : Cut T R) (C' : Cut T' R') (hφ : IsLift T T' φ) (hR : Carries φ R R') (i : Fin C.count) :
    ∃ j g, C.Restricts C' φ i j g := by
  obtain ⟨j, g, δ, mem, hg⟩ := C'.exists_of_isPiece ((C.isPiece i).comp_lift hφ.inv hR.inv)
  have induces : Induces (C.collapse i) (C'.collapse j) (δ * φ) g := fun x => by simpa using hg (φ x)
  exact ⟨j, g, (C.isPiece i).isLift (C'.isPiece j) (hφ.deck_mul mem) induces, δ, mem, induces⟩

namespace Restricts

theorem one : C.Restricts C 1 i i 1 := ⟨.one _, 1, one_mem _, .one⟩

theorem mul (hψ : IsLift T' T'' ψ) (hh : C'.Restricts C'' ψ j k h) (hg : C.Restricts C' φ i j g) :
    C.Restricts C'' (ψ * φ) i k (h * g) := by
  obtain ⟨⟨lh, δ', mem', ih⟩, lg, δ, mem, ig⟩ := And.intro hh hg
  exact ⟨lh.mul lg, _, mul_mem mem' (hψ.conj_mem mem), by simpa [mul_assoc] using ih.mul ig⟩

theorem inv (hφ : IsLift T T' φ) (hg : C.Restricts C' φ i j g) : C'.Restricts C φ⁻¹ j i g⁻¹ :=
  let ⟨lg, δ, mem, ig⟩ := hg
  ⟨lg.inv, _, hφ.inv_conj_mem (inv_mem mem), by simpa using ig.inv⟩

/-- The restriction is unique as a class. -/
theorem unique (hg : C.Restricts C' φ i j g) (hh : C.Restricts C' φ i j' h) : j = j' ∧ h * g⁻¹ ∈ (C'.piece j).deck := by
  obtain ⟨⟨-, δ', mem', ih⟩, -, δ, mem, ig⟩ := And.intro hh hg
  have deck : δ' * φ * (δ * φ)⁻¹ ∈ T'.deck := by simpa [mul_assoc] using mul_mem mem' (inv_mem mem)
  obtain rfl := C'.eq_of_induces deck (ih.mul ig.inv)
  exact ⟨rfl, (C'.isPiece j).mem_deck_of_induces deck (ih.mul ig.inv)⟩

/-- Any lift may represent the restriction. -/
theorem congr_right (hg : C.Restricts C' φ i j g) (same : h * g⁻¹ ∈ (C'.piece j).deck) : C.Restricts C' φ i j h := by
  obtain ⟨lg, δ, mem, ig⟩ := hg
  obtain ⟨γ, hγ, iγ⟩ := ((C'.isPiece j).mem_deck _).1 same
  exact ⟨by simpa using lg.deck_mul same, _, mul_mem hγ mem, by simpa [mul_assoc] using iγ.mul ig⟩

end Restricts

end Cut

end MappingClasses
