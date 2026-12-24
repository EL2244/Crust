import AnyHardCode.Advice.Scale
import AnyHardCode.Tactic.Efficient
import Shared.Algebra.Groups.Index
import Shared.Complexity.PolyTime.Search.Graphs

/-! # Groups that are small enough to be listed

Inside a listed group `Γ`, we find the subgroup that some elements generate by multiplying what we have until nothing new
appears. Every subgroup has logarithmically many generators, so in quasi-polynomial time we can list them all. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Finset

section
variable {G : Type} [Group G] {Γ K T : Finset G} {g h : G} {k : ℕ}

/-! ## Subgroups as finite sets -/

/-- The finite set `K` is a subgroup. -/
abbrev IsGroup (K : Finset G) : Prop := ∀ g ∈ Subgroup.closure K, g ∈ K

open Classical in
/-- The subgroups of `Γ`. -/
def subgroupsOf (Γ : Finset G) : Finset (Finset G) := {K ∈ Γ.powerset | IsGroup K}

theorem mem_subgroupsOf : K ∈ subgroupsOf Γ ↔ K ⊆ Γ ∧ IsGroup K := by simp [subgroupsOf]

namespace IsGroup

theorem mem_closure (group : IsGroup K) : g ∈ Subgroup.closure K ↔ g ∈ K := ⟨group g, (Subgroup.subset_closure ·)⟩

theorem card_closure (group : IsGroup K) : Nat.card (Subgroup.closure (K : Set G)) = #K :=
  Nat.subtype_card K fun _ => group.mem_closure.symm

theorem closure_subset (group : IsGroup Γ) (subset : T ⊆ Γ) : ∀ g ∈ Subgroup.closure T, g ∈ Γ := fun g mem =>
  group g (Subgroup.closure_mono subset mem)

theorem inv_mul_mem (group : IsGroup K) (hg : g ∈ K) (hh : h ∈ K) : g⁻¹ * h ∈ K :=
  group _ (mul_mem (inv_mem (Subgroup.subset_closure hg)) (Subgroup.subset_closure hh))

theorem trivial_mem (group : IsGroup Γ) : {1} ∈ subgroupsOf Γ := by
  simpa [mem_subgroupsOf, IsGroup, Subgroup.closure_singleton_one] using group 1 (one_mem _)

variable [DecidableEq G]

theorem coset_eq (group : IsGroup K) (mem : g⁻¹ * h ∈ K) : K.image (g * ·) = K.image (h * ·) :=
  eq_of_subset_of_card_le (image_subset_iff.2 fun k hk => mem_image.2 ⟨_, group.inv_mul_mem mem hk, by group⟩)
    (by simp only [card_image_of_injective _ (mul_right_injective _), le_rfl])

/-- The cosets of `K` cover `Γ`. -/
theorem card_le (group : IsGroup K) (Γ : Finset G) : #Γ ≤ #(Γ.image fun g => K.image (g * ·)) * #K := by
  refine (card_le_card fun g mem => ?_).trans (card_biUnion_le_card_mul _ id _ (forall_mem_image.2 fun _ _ => card_image_le))
  exact mem_biUnion.2 ⟨_, mem_image_of_mem _ mem, mem_image.2 ⟨1, group 1 (one_mem _), mul_one g⟩⟩

end IsGroup

/-! ## Generating a subgroup -/

variable [DecidableEq G]

/-- The elements of `Γ` that are reached from `T` in `k` rounds of multiplication. -/
@[efficient] def reached [Coded G] (Γ T : Finset G) (k : ℕ) : Finset Γ :=
  (fun S => S ∪ ({g | ∃ a ∈ S, ∃ b ∈ S, a.1 * b.1 = g.1} : Finset Γ))^[k] {g | g.1 = 1 ∨ g.1 ∈ T}

variable [Coded G]

/-- The group that `T` generates, if it lies in `Γ`. -/
@[efficient] def closureIn (Γ T : Finset G) : Finset G := (reached Γ T (Fintype.card Γ)).image fun g => g.1

theorem mem_reached_zero {g : Γ} : g ∈ reached Γ T 0 ↔ g.1 = 1 ∨ g.1 ∈ T := by simp [reached]

theorem mem_reached_succ {g : Γ} :
    g ∈ reached Γ T (k + 1) ↔ g ∈ reached Γ T k ∨ ∃ a ∈ reached Γ T k, ∃ b ∈ reached Γ T k, a.1 * b.1 = g.1 := by
  rw [reached, Function.iterate_succ_apply', mem_union, mem_filter_univ, reached]

theorem mem_closure_of_mem_reached {g : Γ} (mem : g ∈ reached Γ T k) : g.1 ∈ Subgroup.closure T := by
  induction k generalizing g with
  | zero => exact (mem_reached_zero.1 mem).elim (· ▸ one_mem _) (Subgroup.subset_closure ·)
  | succ k ih => exact (mem_reached_succ.1 mem).elim ih fun ⟨_, ha, _, hb, product⟩ => product ▸ mul_mem (ih ha) (ih hb)

variable [Finite G]

theorem mem_closureIn (inside : ∀ g ∈ Subgroup.closure T, g ∈ Γ) : g ∈ closureIn Γ T ↔ g ∈ Subgroup.closure T := by
  refine ⟨fun mem => (mem_image.1 mem).elim fun _ h => h.2 ▸ mem_closure_of_mem_reached h.1,
    fun mem => mem_image.2 ⟨⟨g, inside g mem⟩, ?_, rfl⟩⟩
  have stable : reached Γ T (Fintype.card Γ + 1) = reached Γ T (Fintype.card Γ) :=
    (Function.iterate_succ_apply' ..).trans (iterate_card_fixed (fun _ => subset_union_left) _)
  have first : reached Γ T 0 ⊆ reached Γ T (Fintype.card Γ) :=
    monotone_nat_of_le_succ (fun _ _ old => mem_reached_succ.2 (.inl old)) (Nat.zero_le _)
  have monoid {g} := SetLike.ext_iff.1 (Subgroup.closure_toSubmonoid_of_finite (s := (T : Set G))) g
  induction monoid.1 mem using Submonoid.closure_induction with
  | one => exact first (mem_reached_zero.2 (.inl rfl))
  | mem _ generator => exact first (mem_reached_zero.2 (.inr generator))
  | mul _ _ ha hb iha ihb =>
    exact stable.subset (mem_reached_succ.2 (.inr ⟨_, iha (monoid.2 ha), _, ihb (monoid.2 hb), rfl⟩))

theorem IsGroup.closureIn_mem (group : IsGroup Γ) (subset : T ⊆ Γ) : closureIn Γ T ∈ subgroupsOf Γ := by
  have inside := group.closure_subset subset
  have same : (closureIn Γ T : Set G) = Subgroup.closure (T : Set G) := Set.ext fun _ => mem_closureIn inside
  exact mem_subgroupsOf.2 ⟨fun g mem => inside g (same.le mem), fun g mem => same.ge (by simpa [same] using mem)⟩

/-- A new generator leaves fewer elements outside. -/
theorem IsGroup.card_sdiff_closureIn_lt (group : IsGroup Γ) (subset : K ∪ {g} ⊆ Γ) (new : g ∈ Γ \ K) :
    #(Γ \ closureIn Γ (K ∪ {g})) < #(Γ \ K) := by
  have above : K ∪ {g} ⊆ closureIn Γ (K ∪ {g}) := fun _ mem =>
    (mem_closureIn (group.closure_subset subset)).2 (Subgroup.subset_closure mem)
  exact card_lt_card ((ssubset_iff_of_subset (by grind)).2 ⟨g, new, by grind⟩)

end

/-! ## Listing all subgroups -/

theorem ptime_subgroupsOf {α : Type} {e : α → Tree} {V G : α → Type} [∀ a, Fintype (V a)] [∀ a, Group (G a)] [∀ a, Finite (G a)]
    [∀ a, Coded (G a)] {s : ∀ a, Scale (V a)} {Γ : ∀ a, Finset (G a)} (hG : PGroup e G) (hs : PTime e s) (hΓ : PTime e Γ)
    (group : ∀ a, IsGroup (Γ a)) (small : ∀ a, #(Γ a) ≤ (s a).bound 15) : PTime e fun a => subgroupsOf (Γ a) := by
  classical
  have few : Listed e fun a => {T : Finset (Γ a) // #T ≤ (s a).ω ^ 15} :=
    (Listed.coeFinset hΓ).card_le (by polytime) <| Scale.pbound hs 31 fun a => by
      have larger : (s a).bound 15 < (s a).bound 16 :=
        Nat.pow_lt_pow_right one_lt_two (Nat.pow_lt_pow_succ (by linarith [(s a).large]))
      rw [← (s a).bound_pow (j := 16) (k := 15), Fintype.card_coe]
      exact Nat.pow_le_pow_left ((small a).trans_lt larger) _
  refine PTime.congr (f := fun a => univ.image fun T : {T : Finset (Γ a) // #T ≤ (s a).ω ^ 15} =>
    closureIn (Γ a) (T.1.image fun g => g.1)) (by by_parts) fun a => subset_antisymm (fun K mem => ?_)
    (image_subset_iff.2 fun _ _ => (group a).closureIn_mem (by grind))
  obtain ⟨subset, subgroup⟩ := mem_subgroupsOf.1 mem
  obtain ⟨T, inside, generates, order⟩ := Subgroup.exists_finset_closure_eq (K : Set (G a))
  have short : #T ≤ (s a).ω ^ 15 := (Nat.pow_le_pow_iff_right one_lt_two).1 <|
    order.trans (subgroup.card_closure.trans_le ((card_le_card subset).trans (small a)))
  replace inside : T ⊆ Γ a := (coe_subset.1 inside).trans subset
  have same : (T.subtype (· ∈ Γ a)).image (fun g => g.1) = T := (map_eq_image ..).symm.trans (subtype_map_of_mem inside)
  refine mem_image.2 ⟨⟨T.subtype (· ∈ Γ a), by grw [card_subtype, card_filter_le, short]⟩, mem_univ _, Finset.ext fun g => ?_⟩
  rw [same, mem_closureIn ((group a).closure_subset inside), generates, subgroup.mem_closure]

end AnyHardCode.Advice
