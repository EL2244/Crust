import PolynomialFactoring.Group.Tools

/-!
# Invariant groups of rank one

Their operations are invariant, their definable elements form a subgroup, and a large subgroup or the quotient by a
small one is again such a group.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω G H B : Type} [Fintype Ω] [Coding Ω G] [Coding Ω B] [Group G] [Group H] {M N : Coloring Ω}

variable (M G) in
/-- The group `G` is a sort with about `n` elements, and its multiplication is invariant. -/
class HidesGroup : Prop where
  [short : M.Short 300 G]
  mul : M.InvariantMap () fun p : G × G => p.1 * p.2
  rank_le : ∀ g : G, M.rank g ≤ 1
  exists_rank_eq : ∃ g : G, M.rank g = 1

attribute [instance] HidesGroup.short
attribute [invariant] HidesGroup.mul

variable [hidden : M.HidesGroup G]

variable (M G) in
theorem one_definable : M.Determines () (1 : G) :=
  M.determines_the_only (fun g : G => g * g = g) () 1 (mul_one 1) fun g e => mul_left_cancel ((mul_one g).trans e.symm)

@[invariant] theorem invariantMap_group_inv : M.InvariantMap () fun g : G => g⁻¹ :=
  ⟨Invariant.congr (f := fun p : G × G => p.1 * p.2 = 1) (by invariant [one_definable G M])
    fun _ => propext mul_eq_one_iff_inv_eq.symm⟩

theorem invariantMap_group_pow (m : ℕ) : M.InvariantMap () fun g : G => g ^ m := by
  induction m with
  | zero => simpa only [pow_zero] using InvariantMap.const G (one_definable G M)
  | succ m ih =>
    simp only [pow_succ]
    invariant

variable (M G) in
theorem exists_generic_in_group [M.Short 250 B] (b : B) : ∃ g : G, M.rk g b = 1 :=
  let ⟨a, one⟩ := hidden.exists_rank_eq
  let ⟨g, _, generic⟩ := M.exists_generic a () b
  ⟨g, by ranks⟩

variable (M G) in
/-- The definable elements form a subgroup. -/
def definableSubgroup : Subgroup G where
  carrier := {g | M.Determines () g}
  one_mem' := one_definable G M
  mul_mem' {g h} (hg : M.Determines () g) (hh : M.Determines () h) := show M.Determines () (g * h) by determined
  inv_mem' {g} (hg : M.Determines () g) := show M.Determines () g⁻¹ by determined

theorem mem_definableSubgroup {g : G} : g ∈ definableSubgroup G M ↔ M.Determines () g := Iff.rfl

/-- Rank one is a matter of size, so it survives the fixing of any number of points. -/
theorem Refines.hidesGroup (finer : N.Refines M) : N.HidesGroup G := by
  have := finer.short 300 G
  have := Coding.finite Ω G
  have := Fintype.ofFinite G
  obtain ⟨g, one⟩ := hidden.exists_rank_eq
  have lower := Invariant.pow_rk_le (M := M) (b := ()) (S := univ) (by invariant) (mem_univ g)
  have upper := card_le_of_rk_le (M := M) (b := ()) (S := (univ : Finset G)) fun g _ => hidden.rank_le g
  have gap := M.slack_pow_lt_size 2
  have := M.slack_pos
  have := M.size_pos
  rw [show M.rk g () = 1 from one] at lower
  have le (g : G) : N.rank g ≤ 1 := Invariant.rk_le (S := univ) (by invariant) (mem_univ g)
    (by rw [pow_succ]; nlinarith)
  obtain ⟨g, -, positive⟩ := N.exists_lt_rk () (k := 0) (S := (univ : Finset G)) (by nlinarith)
  exact ⟨finer.invariantMap hidden.mul, le, g, le_antisymm (le g) positive⟩

/-- An invariant subgroup with an element of rank one is again an invariant group of rank one. -/
theorem hidesGroup_subgroup (F : Subgroup G) (hF : M.Invariant () (· ∈ F)) {g : G} (mem : g ∈ F) (one : M.rank g = 1) :
    ∃ _ : Coding Ω F, M.HidesGroup F ∧ M.InvariantMap () fun g : F => g.val := by
  obtain ⟨coding, short, map⟩ := exists_coding_of_injective (M := M) 300 (f := fun g : F => g.val) Subtype.val_injective
    (hF.congr fun g => propext ⟨fun ⟨x, e⟩ => e ▸ x.2, fun h => ⟨⟨g, h⟩, rfl⟩⟩)
  have same_rank (x : F) : M.rank x = M.rank x.val := by ranks only [map.determines_argument Subtype.val_injective x]
  exact ⟨coding, ⟨map.of_comp Subtype.val_injective
      (show M.InvariantMap () fun p : F × F => p.1.val * p.2.val by invariant),
    fun x => (same_rank x).trans_le (hidden.rank_le _), ⟨g, mem⟩, (same_rank _).trans one⟩, map⟩

/-- So is the quotient by the definable elements, since a coset has the same rank as its members. -/
theorem hidesGroup_quotient (π : G →* H) (onto : Function.Surjective π)
    (kernel : ∀ g h, π g = π h ↔ M.Determines () (g⁻¹ * h)) : ∃ _ : Coding Ω H, M.HidesGroup H := by
  obtain ⟨coding, short, map⟩ := exists_coding_of_surjective (M := M) 300 onto (by simp only [kernel]; invariant)
  have same_rank (g : G) : M.rank (π g) = M.rank g := by
    obtain ⟨h, e, generic⟩ := M.exists_generic_with (fun h => π g = π h) (π g) g g rfl
    have : M.Determines g (g * (g⁻¹ * h)) := by determined [(kernel g h).1 e]
    rw [mul_inv_cancel_left] at this
    ranks
  obtain ⟨g, one⟩ := hidden.exists_rank_eq
  refine ⟨coding, ?_, onto.forall.2 fun g => (same_rank g).trans_le (hidden.rank_le g), π g, (same_rank g).trans one⟩
  refine InvariantMap.descend (π := fun p : G × G => (π p.1, π p.2)) (by invariant) (onto.prodMap onto) ?_
  simp only [← map_mul]
  invariant

end PolynomialFactoring.Coloring
