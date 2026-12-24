import Shared.LinearAlgebra.Subspaces

/-!
# Codimension (Section 4.1)

`codim X Y` is the number of independent equations that `Y` imposes on the vectors of `X`.
-/

namespace TwoWayAutomata

open Module Submodule

variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- The codimension of `X ⊓ Y` in `X`. -/
noncomputable def codim (X Y : Submodule F V) : ℕ := finrank F X - finrank F (X ⊓ Y : Submodule F V)

variable [FiniteDimensional F V] {X X' Y Y' : Submodule F V}

theorem codim_add_finrank_inf (X Y : Submodule F V) : codim X Y + finrank F (X ⊓ Y : Submodule F V) = finrank F X :=
  Nat.sub_add_cancel (finrank_mono inf_le_left)

theorem codim_le_finrank (X Y : Submodule F V) : codim X Y ≤ finrank F V := (Nat.sub_le _ _).trans X.finrank_le

theorem codim_eq_zero : codim X Y = 0 ↔ X ≤ Y := by
  rw [codim, Nat.sub_eq_zero_iff_le]
  exact ⟨fun h => inf_eq_left.1 (eq_of_le_of_finrank_le inf_le_left h), fun h => finrank_mono (le_inf le_rfl h)⟩

theorem codim_ker (X : Submodule F V) (f : V →ₗ[F] W) : codim X (LinearMap.ker f) = finrank F (X.map f) :=
  Nat.sub_eq_of_eq_add (finrank_map_add_finrank_inf_ker f X).symm

/-- The codimension is the dimension of the image of `X` in `V / Y`. -/
theorem codim_eq_finrank_map (X Y : Submodule F V) : codim X Y = finrank F (X.map Y.mkQ) := by
  rw [← codim_ker, ker_mkQ]

theorem codim_mono_left (h : X ≤ X') : codim X Y ≤ codim X' Y := by
  rw [codim_eq_finrank_map, codim_eq_finrank_map]
  exact finrank_mono (map_mono h)

/-- Equations cannot imply more independent equations than their own number. Here those of `Y` imply those of `Y'` on
`X`. This is the fact that fails for inequalities. -/
theorem codim_anti_right (h : X ⊓ Y ≤ Y') : codim X Y' ≤ codim X Y :=
  Nat.sub_le_sub_left (finrank_mono (le_inf inf_le_left h)) _

/-- Imposing the equations of `Y`, and then those of `Y'`. -/
theorem codim_inf (X Y Y' : Submodule F V) : codim X (Y ⊓ Y') = codim X Y + codim (X ⊓ Y) Y' := by
  have h₁ := codim_add_finrank_inf X Y
  have h₂ := codim_add_finrank_inf (X ⊓ Y) Y'
  have h₃ := codim_add_finrank_inf X (Y ⊓ Y')
  rw [inf_assoc] at h₂
  omega

/-- Codimensions add up along a chain. -/
theorem codim_add_codim (h : Y ≤ X) (h' : Y' ≤ Y) : codim X Y + codim Y Y' = codim X Y' := by
  simpa only [inf_eq_right.2 h, inf_eq_right.2 h'] using (codim_inf X Y Y').symm

theorem codim_inf_le (X Y Y' : Submodule F V) : codim X (Y ⊓ Y') ≤ codim X Y + codim X Y' :=
  (codim_inf X Y Y').trans_le (Nat.add_le_add_left (codim_mono_left inf_le_left) _)

theorem codim_finsetInf_le {ι : Type} {s : Finset ι} {Y : ι → Submodule F V} {c : ℕ} (h : ∀ i ∈ s, codim X (Y i) ≤ c) :
    codim X (s.inf Y) ≤ s.card * c := by
  induction s using Finset.cons_induction with
  | empty => simp [codim_eq_zero]
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.inf_cons, Finset.card_cons, Nat.succ_mul, add_comm]
    exact (codim_inf_le ..).trans (Nat.add_le_add h.1 (ih h.2))

theorem codim_map [FiniteDimensional F W] (f : V →ₗ[F] W) (X : Submodule F V) (Y : Submodule F W) :
    codim (X.map f) Y = codim X (Y.comap f) := by
  rw [codim_eq_finrank_map, ← map_comp, ← codim_ker, LinearMap.ker_comp, ker_mkQ]

end TwoWayAutomata
