import MappingClasses.Groups.Marking
import MappingClasses.Groups.DehnNielsenBaer

/-!
# From the free group to mapping classes

On the surface with the boundary word `W`, every endomorphism of the free group that fixes `W` is induced by a class, by
the theorem of Dehn, Nielsen and Baer. This is how we write down particular classes. To tell them apart we can use
homology, which does not see the loop around the puncture, and so does not notice whether the puncture is filled in.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

namespace Marking

variable {α : Type} {W : List (α × Bool)} (M : Marking W) {φ φ' : Perm Cusp} {ψ ψ' : FreeGroup α →* FreeGroup α}

/-- The lift `φ` acts on the fundamental group as `ψ`. -/
protected structure Induces (φ : Perm Cusp) (ψ : FreeGroup α →* FreeGroup α) : Prop where
  isLift : IsLift M.T M.T φ
  conj : ∀ w, φ * (M.iso w).1 * φ⁻¹ = (M.iso (ψ w)).1

theorem exists_word {γ : Perm Cusp} (h : γ ∈ M.T.deck) : ∃ w, (M.iso w).1 = γ :=
  ⟨M.iso.symm ⟨γ, h⟩, by simp⟩

/-- All the cusps lie over the one puncture. -/
theorem exists_apply_eq_top (p : Cusp) : ∃ w, (M.iso w).1 p = ⊤ := by
  obtain ⟨n, one⟩ := Set.ncard_eq_one.1 (M.T.ncard_range_puncture.trans M.vertices_eq)
  have same (x : Cusp) : M.T.puncture x = n := one.subset ⟨x, rfl⟩
  obtain ⟨γ, mem, eq⟩ := puncture_eq_iff.1 ((same p).trans (same ⊤).symm)
  obtain ⟨w, rfl⟩ := M.exists_word mem
  exact ⟨w, eq⟩

/-- Every lift acts on the fundamental group. -/
theorem exists_action (h : IsLift M.T M.T φ) : ∃ ψ, M.Induces φ ψ := by
  choose ψ hψ using fun w => M.exists_word (h.conj_mem (M.iso w).2)
  exact ⟨.mk' ψ fun _ _ => M.iso.injective (Subtype.ext (by simp [hψ])), h, fun w => (hψ w).symm⟩

/-- Every endomorphism that fixes the boundary word is induced by a class. -/
theorem exists_induces (fixed : ψ (.mk W) = .mk W) : ∃ φ, M.Induces φ ψ := by
  have peripheral : IsPeripheralHom M.T M.T fun γ => (M.iso (ψ (M.T.holonomy (fun e => .mk (M.label e)) γ))).1 := by
    refine .of_orbits (fun _ _ => Subtype.prop _) (fun γ hγ δ hδ => ?_) fun p => ?_
    · simp [M.isCocycle.holonomy_mul hγ hδ]
    · obtain ⟨w, eq⟩ := M.exists_apply_eq_top p
      have around : M.T.loop ⊤ = (M.iso (.mk W)⁻¹).1 := by rw [map_inv, Subgroup.coe_inv, M.iso_boundary, inv_inv]
      exact ⟨_, (M.iso w).2, ⊤, by rw [eq, around, M.holonomy_iso, map_inv ψ, fixed]⟩
  obtain ⟨φ, isLift, conj⟩ := peripheral.exists_isLift le_rfl
  exact ⟨φ, isLift, fun w => by rw [conj _ (M.iso w).2, M.holonomy_iso]⟩

/-- The loops around the puncture vanish in homology. -/
theorem eq_one_of_apply_eq (hW : IsBoundaryWord W) (b : FreeGroup α →* Multiplicative ℤ) {w : FreeGroup α} {p : Cusp}
    (fixed : (M.iso w).1 p = p) : b w = 1 := by
  classical
  have boundary : b (.mk W) = 1 := by
    have : Fintype α := .ofList (W.map Prod.fst) fun a => List.mem_map.2 ⟨(a, true), hW.mem _, rfl⟩
    rw [← FreeGroup.lift.apply_symm_apply b, FreeGroup.lift_mk, ← List.prod_toFinset _ hW.nodup,
      Finset.eq_univ_of_forall fun l => List.mem_toFinset.2 (hW.mem l), Fintype.prod_prod_type]
    simp
  obtain ⟨u, top⟩ := M.exists_apply_eq_top p
  obtain ⟨k, eq⟩ := exists_eq_zpow_loop (M.iso (u * w * u⁻¹)).2 (p := ⊤) (by simp [← top, fixed])
  have power : u * w * u⁻¹ = .mk W ^ (-k) := M.iso.injective (Subtype.ext (eq.trans (by simp [M.iso_boundary])))
  simpa [boundary] using congrArg b power

/-- So do all contractible loops, whether the surface is closed or not. -/
theorem eq_one_of_contractible (hW : IsBoundaryWord W) (b : FreeGroup α →* Multiplicative ℤ) {w : FreeGroup α}
    {closed : Bool} (h) (mem : (M.iso w).1 ∈ Surface.contractible ⟨M.T, closed, h⟩) : b w = 1 := by
  have le : Surface.contractible ⟨M.T, closed, h⟩ ≤ b.ker.map (M.T.deck.subtype.comp M.iso.toMonoidHom) := by
    rw [Surface.contractible, Subgroup.closure_le]
    rintro γ ⟨-, mem, p, fixed⟩
    obtain ⟨w, rfl⟩ := M.exists_word mem
    exact ⟨w, M.eq_one_of_apply_eq hW b fixed, rfl⟩
  obtain ⟨w', one, eq⟩ := le mem
  exact M.iso.injective (Subtype.ext eq) ▸ one

variable {M}

theorem Induces.one : M.Induces 1 (.id _) := ⟨.one _, by simp⟩

theorem Induces.mul (h : M.Induces φ ψ) (h' : M.Induces φ' ψ') : M.Induces (φ * φ') (ψ.comp ψ') :=
  ⟨h.isLift.mul h'.isLift, fun w => by simp [← h.conj, ← h'.conj, mul_assoc]⟩

/-- A lift is determined by its action. -/
theorem Induces.unique (h : M.Induces φ ψ) (h' : M.Induces φ' ψ) : φ = φ' := M.T.eq_of_conj_eq fun γ mem => by
  obtain ⟨w, rfl⟩ := M.exists_word mem
  rw [h.conj, h'.conj]

/-- A lift fixes `∞` if and only if it fixes the boundary word. -/
theorem Induces.apply_top_iff (h : M.Induces φ ψ) : φ ⊤ = ⊤ ↔ ψ (.mk W) = .mk W := by
  rw [← M.iso.injective.eq_iff, Subtype.ext_iff, ← h.conj, M.iso_boundary, ← conj_inv, ← h.isLift.loop_apply, inv_inj,
    M.T.loop_injective.eq_iff]

end Marking

end MappingClasses
