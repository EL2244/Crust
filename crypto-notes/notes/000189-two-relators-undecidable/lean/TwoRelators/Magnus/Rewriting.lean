import TwoRelators.Magnus.ComputingWords

/-!
# What is proved by induction on the relator

The words that omit a letter of the relator form a *Magnus subgroup*. Magnus proved that such a subgroup is free on its
letters (the Freiheitssatz), and that membership in it is decidable. `Rewrites` says both at once: an algorithm turns every
word that equals a member of the subgroup into that very member.

The induction starts with the relators that are powers of a single letter.
-/

namespace TwoRelators.Magnus

open Complexity FreeGroup

variable {X G : Type} [Group G] {r g h : FreeGroup X} {z : X}

/-- The element that a word stands for in the group with the single relator `r`. -/
def residue (r : FreeGroup X) : FreeGroup X →* PresentedGroup {r} := PresentedGroup.mk _

@[simp] theorem residue_self (r : FreeGroup X) : residue r r = 1 := PresentedGroup.one_of_mem rfl

theorem exists_comp_residue (φ : FreeGroup X →* G) (hr : φ r = 1) :
    ∃ ψ : PresentedGroup {r} →* G, ∀ g, ψ (residue r g) = φ g :=
  ⟨QuotientGroup.lift _ φ (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 hr)), fun _ => rfl⟩

theorem map_eq_of_residue_eq (φ : FreeGroup X →* G) (hr : φ r = 1) (e : residue r g = residue r h) : φ g = φ h := by
  obtain ⟨ψ, hψ⟩ := exists_comp_residue φ hr
  rw [← hψ, e, hψ]

variable [Coded X] [DecidableEq X] {M M' : Subgroup (FreeGroup X)}

/-- An algorithm rewrites words modulo `r`, and turns each word that is congruent to some `u ∈ M` into `u`. -/
def Rewrites (r : FreeGroup X) (M : Subgroup (FreeGroup X)) : Prop :=
  ∃ f : FreeGroup X → FreeGroup X, TuringComputable f ∧ (∀ g, residue r (f g) = residue r g) ∧
    ∀ g, ∀ u ∈ M, residue r g = residue r u → f g = u

/-- Words can be rewritten into each of the Magnus subgroups of `r`. -/
def IsSolved (r : FreeGroup X) : Prop := ∀ z ∈ support r, Rewrites r (span {z}ᶜ)

theorem Rewrites.mono : Rewrites r M → M' ≤ M → Rewrites r M'
  | ⟨f, hf, sound, complete⟩, le => ⟨f, hf, sound, fun g u hu => complete g u (le hu)⟩

/-- The relator imposes no relation on `M`. -/
theorem Rewrites.injOn : Rewrites r M → Set.InjOn (residue r) M
  | ⟨_, _, _, complete⟩, u, hu, v, hv, e => (complete u u hu rfl).symm.trans (complete u v hv e)

/-- **The relator `zⁿ`.** Reducing all levels modulo `n` gives a normal form. -/
theorem rewrites_of_one_letter (hr : support r ⊆ {z}) : Rewrites r (span {z}ᶜ) := by
  obtain ⟨_, hu, hr⟩ := support_subset_iff.1 hr
  rw [span, Set.image_singleton, Subgroup.mem_closure_singleton] at hu
  obtain ⟨n, rfl⟩ := hu
  refine ⟨relevel z (· % n), computable_relevel z (by computable), fun g => ?_, fun g u hu e => ?_⟩
  · have order : residue r (of z) ^ n = 1 := by simpa using map_eq_one_of_isConj _ hr.symm (residue_self r)
    have power (i : ℤ) : residue r (of z) ^ (i % n) = residue r (of z) ^ i := (zpow_eq_zpow_emod i order).symm
    have marked (v) : residue r (unmark z (move (· % n) v)) = residue r (unmark z v) :=
      map_eq_of_span (((residue r).comp (unmark z)).comp (move (· % n))) ((residue r).comp (unmark z)) (mem_span_univ v)
        (by simp [power])
    simp [relevel, marked, power, unmark_mark]
  · -- The words that can be inserted anywhere without changing the result form a normal subgroup, which contains `zⁿ`.
    let N : Subgroup (FreeGroup X) :=
      { carrier := {h | ∀ p q, relevel z (· % n) (p * (h * q)) = relevel z (· % n) (p * q)}
        one_mem' := by simp
        mul_mem' := fun hg hh p q => by rw [mul_assoc, hg, hh]
        inv_mem' := fun hg p q => by rw [← hg, mul_inv_cancel_left] }
    have normal : N.Normal := ⟨fun h hh c p q => by simpa [mul_assoc] using hh (p * c) (c⁻¹ * q)⟩
    have power : of z ^ n ∈ N := fun p q => by simp [relevel, ← add_assoc, add_right_comm _ n]
    obtain ⟨c, hc⟩ := isConj_iff.1 hr
    have insertable : g * u⁻¹ ∈ N :=
      Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 (hc ▸ normal.conj_mem _ power c))
        (PresentedGroup.mk_eq_one_iff.1 (show residue r (g * u⁻¹) = 1 by simp [e]))
    have flat : height z u = 0 ∧ move (· % n) (mark z u) = mark z u :=
      span_induction hu (by simp) (fun x (hx : x ≠ z) => by simp [hx]) (fun u v hu hv => by simp [shift, hu, hv])
        fun u hu => by simp [shift, hu]
    calc relevel z (· % n) g = relevel z (· % n) u := by simpa using insertable 1 u
      _ = u := by simp [relevel, flat, unmark_mark]

end TwoRelators.Magnus
