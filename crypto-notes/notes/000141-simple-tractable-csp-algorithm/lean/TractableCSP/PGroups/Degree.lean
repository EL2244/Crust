import Mathlib

/-!
# Two facts about finite p-groups

The paper uses that the augmentation ideal of a p-group is nilpotent. We use this in its dual form, in which the element
h - 1 of the group ring acts on functions as a derivative: every function from a p-group G to the integers modulo p has a
degree below |G|. The second fact follows from the first: the elements of a proper subgroup satisfy a linear equation.
-/

namespace TractableCSP.PGroups
open Finset
variable {G G' : Type} [Group G] [Group G'] {p m n : ℕ} {F F' : G → ZMod p}

/-- The derivative in the direction h. -/
def diff (h : G) : (G → ZMod p) →ₗ[ZMod p] G → ZMod p := .funLeft (ZMod p) (ZMod p) (h * ·) - .id

@[simp] theorem diff_apply (h g : G) : diff h F g = F (h * g) - F g := rfl

/-- The functions of degree less than n: any n derivatives turn them into zero. -/
def degreeLT (p : ℕ) (G : Type) [Group G] : ℕ → Submodule (ZMod p) (G → ZMod p)
  | 0 => ⊥
  | n + 1 => ⨅ h : G, (degreeLT p G n).comap (diff h)

theorem mem_degreeLT_zero : F ∈ degreeLT p G 0 ↔ F = 0 := Submodule.mem_bot _

theorem mem_degreeLT_succ : F ∈ degreeLT p G (n + 1) ↔ ∀ h, diff h F ∈ degreeLT p G n := Submodule.mem_iInf _

theorem diff_mem (degree : F ∈ degreeLT p G n) (h : G) : diff h F ∈ degreeLT p G n := by
  induction n generalizing F h with
  | zero => rw [mem_degreeLT_zero.1 degree, map_zero]; exact zero_mem _
  | succ n ih => exact mem_degreeLT_succ.2 (ih (mem_degreeLT_succ.1 degree h))

theorem degreeLT_mono : Monotone (degreeLT p G) :=
  monotone_nat_of_le_succ fun _ _ degree => mem_degreeLT_succ.2 (diff_mem degree)

theorem shift_mem (degree : F ∈ degreeLT p G n) (h : G) : (fun g => F (h * g)) ∈ degreeLT p G n := by
  have shift : (fun g => F (h * g)) = diff h F + F := by ext; simp
  exact shift ▸ add_mem (diff_mem degree h) degree

theorem comp_mem (degree : F ∈ degreeLT p G n) (φ : G' →* G) : (fun g => F (φ g)) ∈ degreeLT p G' n := by
  induction n generalizing F with
  | zero => rw [mem_degreeLT_zero.1 degree]; exact zero_mem _
  | succ n ih =>
    refine mem_degreeLT_succ.2 fun h => ?_
    have chain : diff h (fun g => F (φ g)) = fun g => diff (φ h) F (φ g) := by ext; simp
    exact chain ▸ ih (mem_degreeLT_succ.1 degree _)

/-- Degrees add in a product. -/
theorem mul_mem_degreeLT {s : ℕ} (degree : F ∈ degreeLT p G m) (degree' : F' ∈ degreeLT p G n) (le : m + n ≤ s + 1) :
    F * F' ∈ degreeLT p G s := by
  induction s using Nat.strong_induction_on generalizing F F' m n with
  | _ s ih =>
    obtain _ | m := m
    · simp [mem_degreeLT_zero.1 degree]
    obtain _ | n := n
    · simp [mem_degreeLT_zero.1 degree']
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    refine mem_degreeLT_succ.2 fun h => ?_
    have leibniz : diff h (F * F') = diff h F * (fun g => F' (h * g)) + F * diff h F' := by ext; simp; ring
    rw [leibniz]
    exact add_mem (ih s s.lt_add_one (mem_degreeLT_succ.1 degree h) (shift_mem degree' h) (by omega))
      (ih s s.lt_add_one degree (mem_degreeLT_succ.1 degree' h) (by omega))

theorem prod_mem_degreeLT {V : Type} {F : V → G → ZMod p} (degree : ∀ v, F v ∈ degreeLT p G (n + 1)) (T : Finset V) :
    ∏ v ∈ T, F v ∈ degreeLT p G (n * #T + 1) := by
  induction T using Finset.cons_induction with
  | empty => exact mem_degreeLT_succ.2 fun h => mem_degreeLT_zero.2 (by ext; simp)
  | cons v T new ih =>
    rw [prod_cons, card_cons]
    exact mul_mem_degreeLT (degree v) ih (by rw [mul_add_one]; omega)

variable [Finite G] [Fact p.Prime]

/-- If some function has degree at least n, then some function has degree exactly n. The reason is that a p-group that acts
on a nonzero vector space modulo p fixes a nonzero vector. -/
theorem degreeLT_lt_succ (pGroup : IsPGroup p G) (proper : degreeLT p G n ≠ ⊤) :
    degreeLT p G n < degreeLT p G (n + 1) := by
  let W := degreeLT p G n
  let Q := (G → ZMod p) ⧸ W
  let : MulAction G Q :=
    { smul := fun h => W.mapQ W (.funLeft _ _ (h⁻¹ * ·)) fun _ degree => shift_mem degree _
      one_smul := by rintro ⟨F⟩; exact congrArg W.mkQ (funext fun g => congrArg F (by simp))
      mul_smul := by rintro h h' ⟨F⟩; exact congrArg W.mkQ (funext fun g => congrArg F (by simp [mul_assoc])) }
  have : Finite Q := .of_surjective _ W.mkQ_surjective
  have divides : p ∣ Nat.card Q := by
    obtain ⟨F, high⟩ : ∃ F, F ∉ W := not_forall.1 fun all => proper (Submodule.eq_top_iff'.2 all)
    have order : addOrderOf (W.mkQ F) = p := addOrderOf_eq_prime
      (by rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]) (by simpa using high)
    exact (dvd_of_eq order.symm).trans (addOrderOf_dvd_natCard _)
  obtain ⟨⟨F⟩, fixed, nonzero⟩ := pGroup.exists_fixed_point_of_prime_dvd_card_of_fixed_point Q divides (a := 0) fun _ => rfl
  refine SetLike.lt_iff_le_and_exists.2 ⟨degreeLT_mono n.le_succ, F, mem_degreeLT_succ.2 fun h => ?_,
    fun low => nonzero ((Submodule.Quotient.mk_eq_zero W).2 low).symm⟩
  have low : diff h⁻¹⁻¹ F ∈ W := (Submodule.Quotient.eq W).1 (fixed h⁻¹)
  rwa [inv_inv] at low

/-- **Nilpotence.** Every function on a p-group has a degree below the order of the group. -/
theorem mem_degreeLT_card (pGroup : IsPGroup p G) (F : G → ZMod p) : F ∈ degreeLT p G (Nat.card G) := by
  have := Fintype.ofFinite G
  have grows (n : ℕ) (proper : degreeLT p G n ≠ ⊤) : n ≤ Module.finrank (ZMod p) (degreeLT p G n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have proper := ne_top_of_le_ne_top proper (degreeLT_mono n.le_succ)
      exact (ih proper).trans_lt (Submodule.finrank_lt_finrank_of_lt (degreeLT_lt_succ pGroup proper))
  by_contra high
  have proper : degreeLT p G (Nat.card G) ≠ ⊤ := fun all => high (all ▸ Submodule.mem_top)
  have := (grows _ proper).trans_lt (Submodule.finrank_lt proper)
  rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card] at this
  exact lt_irrefl _ this

/-- On the subgroup K, the function χ is a homomorphism. -/
def IsCharacter {p : ℕ} (K : Subgroup G) (χ : G → ZMod p) : Prop := ∀ g ∈ K, ∀ g' ∈ K, χ (g * g') = χ g + χ g'

/-- **A proper subgroup satisfies a linear equation.** If K is not contained in H, then some nonzero character of K is
constant on the cosets of H. -/
theorem exists_character (pGroup : IsPGroup p G) (K H : Subgroup G) :
    ∃ χ : G → ZMod p, IsCharacter K χ ∧ (∀ g, ∀ h ∈ H, χ (g * h) = χ g) ∧ (¬ K ≤ H → ∃ g ∈ K, χ g ≠ 0) := by
  classical
  by_cases inside : K ≤ H
  · exact ⟨0, by simp [IsCharacter, inside]⟩
  -- Start from the indicator of H, and differentiate for as long as the result is not constant on K.
  obtain ⟨n, F, degree, cosets, g, hg, varies⟩ :
      ∃ n, ∃ F ∈ degreeLT p G n, (∀ g, ∀ h ∈ H, F (g * h) = F g) ∧ ∃ g ∈ K, F g ≠ F 1 := by
    obtain ⟨g, hg, outside⟩ := SetLike.not_le_iff_exists.1 inside
    exact ⟨_, fun g => if g ∈ H then 1 else 0, mem_degreeLT_card pGroup _,
      fun g h hh => by simp only [H.mul_mem_cancel_right hh], g, hg, by simp [outside]⟩
  induction n generalizing F g with
  | zero => simp [mem_degreeLT_zero.1 degree] at varies
  | succ n ih =>
    by_cases linear : ∀ h ∈ K, ∀ g ∈ K, diff h F g = diff h F 1
    · refine ⟨fun g => F g - F 1, fun h hh g hg => ?_, fun g h hh => by simp only [cosets g h hh],
        fun _ => ⟨g, hg, sub_ne_zero.2 varies⟩⟩
      have := linear h hh g hg
      simp only [diff_apply, mul_one] at this
      linear_combination this
    · simp only [not_forall] at linear
      obtain ⟨h, -, g, hg, varies⟩ := linear
      exact ih _ (mem_degreeLT_succ.1 degree h) (fun g h' hh' => by simp only [diff_apply, ← mul_assoc, cosets _ h' hh'])
        g hg varies

end TractableCSP.PGroups
