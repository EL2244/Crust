import ShiftConjugacy.Criterion
import ShiftConjugacy.Corollaries
/-!
# Williams' conjecture fails only by a finite amount (Corollary 3.2)

Two order isomorphisms with the same class differ by a conjugacy, and there are only finitely many classes.
-/
namespace ShiftConjugacy
variable {n m l : ℕ} {A : Mat n} {B : Mat m} {C : Mat l}

theorem InfiniteMixing.finite_missing (hA : InfiniteMixing A) : Finite (Missing (orbitCount A)) := by
  obtain ⟨q, long⟩ := ((mixing_toInt A).2 hA).eventually_orbits_pos
  exact (Set.finite_Iio q).subset (t := {m | 0 < m ∧ orbitCount A m = 0})
    fun m h => not_le.1 fun le => (long m le).ne' h.2

theorem InfiniteMixing.finite_ob (hA : InfiniteMixing A) : Finite (Ob (orbitCount A)) :=
  let ⟨_, long⟩ := ((mixing_toInt A).2 hA).eventually_orbits_pos; Ob.finite long

/-- One representative for each value that a function takes in a finite type. -/
theorem exists_representatives {α β : Type} [Finite β] (f : α → β) :
    ∃ s : Finset α, s.card ≤ Nat.card β ∧ ∀ a, ∃ b ∈ s, f b = f a := by
  classical
  have := Fintype.ofFinite β
  refine ⟨Finset.univ.image fun c : {c // ∃ a, f a = c} => c.2.choose, Finset.card_image_le.trans ?_, fun a => ?_⟩
  · rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype_le _
  · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨f a, a, rfl⟩), Exists.choose_spec (p := (f · = f a)) _⟩

/-! ## Automorphisms -/

/-- The image of the dimension representation. -/
def realizableSubgroup (A : Mat n) : Subgroup (ModuleIso A A) where
  carrier := {φ | Realizable φ}
  one_mem' := Realizable.refl
  mul_mem' h h' := Realizable.trans h' h
  inv_mem' := Realizable.symm

/-- The order automorphisms of D_A. -/
def orderSubgroup (A : Mat n) : Subgroup (ModuleIso A A) where
  carrier := {φ | IsOrderIso φ}
  one_mem' _ := .rfl
  mul_mem' h h' := IsOrderIso.trans h' h
  inv_mem' := IsOrderIso.symm

/-- On these, the class is a homomorphism. -/
noncomputable def obHom (hA : InfiniteMixing A) : orderSubgroup A →* Multiplicative (Ob (orbitCount A)) :=
  .mk' (fun φ => .ofAdd (ob _ φ.1)) fun φ ψ => (ob_trans hA ψ.1 φ.1).trans (add_comm ..)

/-- **Corollary 3.2(a).** The image of the dimension representation is its kernel. -/
theorem ker_obHom (hA : InfiniteMixing A) : (obHom hA).ker = (realizableSubgroup A).subgroupOf (orderSubgroup A) :=
  Subgroup.ext fun φ => (realizable_iff_ob_eq_zero hA hA φ.2).symm

/-- So the index of this image divides the order of the obstruction group. -/
theorem relIndex_realizable_dvd (hA : InfiniteMixing A) :
    (realizableSubgroup A).relIndex (orderSubgroup A) ∣ Nat.card (Ob (orbitCount A)) := by
  rw [Subgroup.relIndex, ← ker_obHom hA, Subgroup.index_ker]
  exact (obHom hA).range.card_subgroup_dvd_card

/-! ## Conjugacy classes -/

/-- Order isomorphisms from D_A to D_B and to D_C with the same class combine into a realizable one from D_B to D_C. -/
theorem conjugate_of_ob_eq {φ : ModuleIso A B} {ψ : ModuleIso A C} (hA : InfiniteMixing A) (hB : InfiniteMixing B)
    (hC : InfiniteMixing C) (hφ : IsOrderIso φ) (hψ : IsOrderIso ψ) (same : ob (orbitCount A) ψ = ob (orbitCount A) φ) :
    Conjugate (edgeShift B) (edgeShift C) := by
  have zero : ob (orbitCount B) (φ.symm.trans ψ) = 0 := by
    rw [← orbitCount_eq_of_iso φ, ← add_eq_left (a := ob _ φ), ← ob_trans hA]
    exact (congrArg _ (LinearEquiv.ext fun _ => by simp)).trans same
  obtain ⟨h, conjugacy, -⟩ := (realizable_iff_ob_eq_zero hB hC (hφ.symm.trans hψ)).2 zero
  exact ⟨h, conjugacy⟩

/-- **Corollary 3.2(b).** So one matrix for each class that occurs is enough. -/
theorem exists_conjugacy_representatives (hA : InfiniteMixing A) :
    ∃ classes : Finset (Σ l, Mat l), classes.card ≤ Nat.card (Ob (orbitCount A)) ∧
      ∀ {m : ℕ} (B : Mat m), Primitive B → ShiftEquivalent A B →
        ∃ C ∈ classes, Conjugate (edgeShift B) (edgeShift C.2) := by
  classical
  have := hA.finite_ob
  obtain ⟨classes, card, all⟩ := exists_representatives
    fun x : Σ C : Σ l, Mat l, {ψ : ModuleIso A C.2 // IsOrderIso ψ ∧ InfiniteMixing C.2} => ob (orbitCount A) x.2.1
  refine ⟨classes.image Sigma.fst, Finset.card_image_le.trans card, fun {m} B primitive equivalent => ?_⟩
  obtain ⟨_, e⟩ := shiftEquivalent_iff.1 equivalent
  obtain ⟨φ, hφ, -⟩ := e.exists_orderIso 0
  have hB := e.isEquivalence.infiniteMixing hA primitive
  obtain ⟨⟨C, ψ, hψ, hC⟩, mem, same⟩ := all ⟨⟨m, B⟩, φ, hφ, hB⟩
  exact ⟨C, Finset.mem_image_of_mem _ mem, conjugate_of_ob_eq hA hB hC hφ hψ same⟩

end ShiftConjugacy
