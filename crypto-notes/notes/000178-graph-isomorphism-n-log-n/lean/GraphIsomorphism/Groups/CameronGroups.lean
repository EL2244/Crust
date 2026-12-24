import GraphIsomorphism.Groups.Thickness

/-!
# Cameron groups (Definition 5.4)

A Cameron group with parameters `(k, j, r)` has degree `(k choose j) ^ r ≥ k ^ r`, has the section `A_k`, and is an
extension of a subgroup of `S_k ^ r` by the group that it induces on the coordinates.
-/

noncomputable section

namespace GraphIsomorphism

open Equiv Finset

theorem choose_mono_of_le_half {k i j : ℕ} (le : i ≤ j) (half : 2 * j ≤ k) : k.choose i ≤ k.choose j := by
  induction j, le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem mul_self_le_two_pow (r : ℕ) : r * r ≤ 2 * 2 ^ r := by
  induction r with
  | zero => decide
  | succ r ih =>
    have := r.lt_two_pow_self
    rw [Nat.succ_mul_succ]
    omega

variable {Y : Type} {P : Subgroup (Perm Y)} {k j r : ℕ} {φ : Y ≃ (Fin r → Set.powersetCard (Fin k) j)} {g g' : Perm Y}
  {σ σ' : Fin r → Perm (Fin k)} {π π' : Perm (Fin r)}

/-- The identity has only one form as an element of the wreath product. -/
theorem ActsAs.eq_one_of_one (h : ActsAs φ 1 σ π) (pos : 1 ≤ j) (half : 2 * j ≤ k) : (∀ i, σ i = 1) ∧ π = 1 := by
  have lt : j < ENat.card (Fin k) := by simpa using (by omega : j < k)
  have := Set.powersetCard.faithfulSMul (G := Perm (Fin k)) pos lt
  have := Set.powersetCard.nontrivial pos lt
  have acts (ω : Fin r → Set.powersetCard (Fin k) j) (i) : ω (π i) = σ i • ω i := by simpa using h (φ.symm ω) i
  have base (i) : σ i = 1 := eq_of_smul_eq_smul fun s => (acts (fun _ => s) i).symm.trans (one_smul _ s).symm
  refine ⟨base, Equiv.ext fun i => by_contra fun ne : π i ≠ i => ?_⟩
  obtain ⟨s, s', differ⟩ := exists_pair_ne (Set.powersetCard (Fin k) j)
  exact differ (by simpa [base, ne] using acts (fun l => if l = i then s' else s) i)

theorem ActsAs.compose (h : ActsAs φ g σ π) (h' : ActsAs φ g' σ' π') :
    ActsAs φ (g * g') (fun i => σ (π' i) * σ' i) (π * π') := fun ω i => by
  rw [Perm.mul_apply, Perm.mul_apply, h, h', mul_smul]

theorem ActsAs.invert (h : ActsAs φ g σ π) : ActsAs φ g⁻¹ (fun i => (σ (π⁻¹ i))⁻¹) π⁻¹ := fun ω i =>
  eq_inv_smul_iff.2 (by simpa using (h (g⁻¹ ω) (π⁻¹ i)).symm)

namespace IsCameron

theorem two_le (h : IsCameron k j r P) : 2 ≤ k := (Nat.mul_le_mul_left 2 h.2.1).trans h.2.2.1

theorem degree_eq (h : IsCameron k j r P) : Nat.card Y = k.choose j ^ r := by
  obtain ⟨-, -, -, φ, -⟩ := h
  rw [Nat.card_congr φ, Nat.card_fun, Set.powersetCard.card, Nat.card_fin, Nat.card_fin]

theorem pow_le_degree (h : IsCameron k j r P) : k ^ r ≤ Nat.card Y :=
  h.degree_eq ▸ Nat.pow_le_pow_left ((Nat.choose_one_right k).ge.trans (choose_mono_of_le_half h.2.1 h.2.2.1)) r

/-- The same even permutation can be applied in every coordinate. -/
theorem isSection_alt (h : IsCameron k j r P) : IsSection (alternatingGroup (Fin k)) P := by
  obtain ⟨some, pos, half, φ, -, contains⟩ := h
  exact isSection_subgroup_iff.2 ⟨
    { Maps := fun g τ => ActsAs φ g (fun _ => τ.1) 1
      one := fun ω i => by simp
      mul := fun h h' => h.compose h'
      inv := fun h => h.invert
      eq_one := fun h => Subtype.ext ((h.eq_one_of_one pos half).1 ⟨0, some⟩) }, fun τ => contains _ fun _ => τ.2⟩

/-- The order is at most `k! ^ r` times the order of the group induced on the coordinates. -/
theorem exists_top (h : IsCameron k j r P) :
    ∃ Q : Subgroup (Perm (Fin r)), IsSection Q P ∧ Nat.card P ≤ k.factorial ^ r * Nat.card Q := by
  obtain ⟨-, pos, half, φ, inside, -⟩ := h
  let ψ : PartialHom (Perm Y) (Perm (Fin r)) :=
    { Maps := fun g π => ∃ σ, ActsAs φ g σ π
      one := ⟨fun _ => 1, fun ω i => by simp⟩
      mul := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.compose h'⟩
      inv := fun ⟨_, h⟩ => ⟨_, h.invert⟩
      eq_one := fun ⟨_, h⟩ => (h.eq_one_of_one pos half).2 }
  refine ⟨ψ.image P, isSection_subgroup_iff.2 ⟨(PartialHom.into _).comp ψ, fun π =>
    let ⟨g, hg, maps⟩ := π.2; ⟨g, hg, π, maps, rfl⟩⟩, ?_⟩
  choose σ π acts using fun g : P => inside g g.2
  refine (Nat.card_le_card_of_injective (fun g : P => (σ g, (⟨π g, g, g.2, _, acts g⟩ : ψ.image P)))
    fun g g' e => ?_).trans ?_
  · obtain ⟨base, top⟩ := Prod.mk.inj e
    have top : π g = π g' := congrArg Subtype.val top
    refine Subtype.ext (Equiv.ext fun ω => φ.injective (funext ((π g).surjective.forall.2 fun i => ?_)))
    rw [acts g, top, acts g', base]
  · rw [Nat.card_prod, Nat.card_fun, Nat.card_perm, Nat.card_fin, Nat.card_fin]

/-- With `j = r = 1`, the group is a giant. -/
theorem alternatingGroup_le [Fintype Y] [DecidableEq Y] (h : IsCameron k 1 1 P) : alternatingGroup Y ≤ P := by
  obtain ⟨-, -, -, φ, -, contains⟩ := h
  let name : Y ≃ Fin k := φ.trans ((funUnique _ _).trans Set.powersetCard.ofSingleton.symm)
  have named (ω) : (φ ω 0).1 = {name ω} := congrArg Subtype.val (Set.powersetCard.ofSingleton.apply_symm_apply _).symm
  intro τ even
  obtain ⟨g, hg, acts⟩ := contains (fun _ => name.permCongr τ) fun _ => (Perm.sign_permCongr name τ).trans even
  suffices g = τ from this ▸ hg
  exact Equiv.ext fun ω => by simpa [named] using congrArg Subtype.val (acts ω 0)

end IsCameron

end GraphIsomorphism
