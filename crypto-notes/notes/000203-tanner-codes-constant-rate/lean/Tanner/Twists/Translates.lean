import Mathlib

/-!
# One function with a nonzero sum is enough (Lemma C.4, Step 4)

In characteristic `p`, if the values of a function on a `p`-group have a nonzero sum, then its translates are linearly
independent. Where the paper uses that the augmentation ideal is nilpotent, we use the equivalent fact that a `p`-group
fixes a nonzero vector: if there were a relation among the translates, there would be a constant one.
-/

namespace Tanner.Twists
open Finset

variable {F P : Type} [Field F] [Fintype F] [Group P] [Fintype P] {p : ℕ} [CharP F p]

/-- A nonzero space of functions on a `p`-group that is closed under translation contains a nonzero constant. -/
theorem exists_const_mem (hP : IsPGroup p P) {V : Submodule F (P → F)}
    (closed : ∀ a ∈ V, ∀ g, (fun x => a (x * g)) ∈ V) {a : P → F} (ha : a ∈ V) (nonzero : a ≠ 0) :
    ∃ c ≠ (0 : F), (fun _ => c) ∈ V := by
  obtain ⟨n, prime, hn⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨prime⟩
  have : Nontrivial V := ⟨⟨a, ha⟩, 0, fun h => nonzero (congrArg Subtype.val h)⟩
  let _ : MulAction P V :=
    { smul g b := ⟨fun x => b.1 (x * g), closed b.1 b.2 g⟩
      one_smul b := Subtype.ext (funext fun x => congrArg b.1 (mul_one x))
      mul_smul g h b := Subtype.ext (funext fun x => congrArg b.1 (mul_assoc x g h).symm) }
  have dvd : p ∣ Nat.card V := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, hn]
    exact dvd_pow (dvd_pow_self p n.ne_zero) Module.finrank_pos.ne'
  -- So 0 is not the only fixed vector.
  obtain ⟨b, fixed, ne⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point V dvd (a := 0) fun _ => rfl
  have const : b.1 = fun _ => b.1 1 := funext fun g => by
    rw [← congrFun (congrArg Subtype.val (fixed g)) 1]
    exact congrArg b.1 (one_mul g).symm
  exact ⟨b.1 1, fun zero => ne (Subtype.ext (by rw [const, zero]; rfl)), const ▸ b.2⟩

/-- **A function with a nonzero sum has linearly independent translates.** -/
theorem linearIndependent_translates (hP : IsPGroup p P) {f : P → F} (hf : ∑ x, f x ≠ 0) :
    LinearIndependent F fun (g x : P) => f (g * x) := by
  let relations := LinearMap.ker (Fintype.linearCombination F fun (g x : P) => f (g * x))
  have mem (a : P → F) : a ∈ relations ↔ ∀ x, ∑ g, a g * f (g * x) = 0 := by
    simp [relations, Fintype.linearCombination_apply, funext_iff]
  have closed : ∀ a ∈ relations, ∀ h, (fun g => a (g * h)) ∈ relations := fun a ha h => (mem _).2 fun x =>
    (Fintype.sum_equiv (Equiv.mulRight h) _ _ (by simp [mul_assoc])).trans ((mem a).1 ha (h⁻¹ * x))
  refine Fintype.linearIndependent_iff.2 fun a ha => congrFun (not_not.1 fun nonzero : a ≠ 0 => ?_)
  obtain ⟨c, hc, const⟩ := exists_const_mem hP closed ha nonzero
  exact mul_ne_zero hc hf (by simpa [mul_sum] using (mem _).1 const 1)

/-- On a larger group, the translates by a `p`-subgroup are already independent on that subgroup. -/
theorem linearIndependent_translates_of_subgroup {G : Type} [Group G] {P : Subgroup G} [Fintype P] (hP : IsPGroup p P)
    {f : G → F} (hf : ∑ x : P, f x.1 ≠ 0) : LinearIndependent F fun (a : P) (g : G) => f (a.1 * g) :=
  .of_comp (LinearMap.funLeft F F P.subtype) (linearIndependent_translates hP hf)

end Tanner.Twists
