import Shared.Probability.Basic

/-! # Two ways to count words entry by entry -/

namespace ShamirLeakage.Affine

open Finset

variable {H ι β : Type*}

/-- Any `s` of the entries in `J` of the words `word h` can be prescribed. -/
def IndependentEntries (word : H → ι → β) (J : Finset ι) (s : ℕ) : Prop :=
  ∀ T ⊆ J, #T = s → ∀ y : ι → β, ∃ h, ∀ i ∈ T, word h i = y i

theorem IndependentEntries.mono {word : H → ι → β} {J J' : Finset ι} {s : ℕ} (h : IndependentEntries word J s)
    (sub : J' ⊆ J) : IndependentEntries word J' s := fun T hT => h T (hT.trans sub)

/-- In an additive code whose entries in `T` can be prescribed, each of them that is confined to a set of density
`1 / L` costs a factor `L`. -/
theorem pow_mul_card_le_of_confined [AddCommGroup H] [Fintype H] [AddCommGroup β] [Fintype β] {word : H → ι → β}
    (add : ∀ a b i, word (a + b) i = word a i + word b i) {T : Finset ι}
    (onto : ∀ y : ι → β, ∃ h, ∀ i ∈ T, word h i = y i) (S : ι → Finset β) {L : ℕ}
    (sparse : ∀ i ∈ T, L * #(S i) ≤ Fintype.card β) {X : Finset H} (confined : ∀ h ∈ X, ∀ i ∈ T, word h i ∈ S i) :
    L ^ #T * #X ≤ Fintype.card H := by
  classical
  have uniform : law (fun h (i : T) => word h i) = unif (T → β) :=
    law_of_surjective (AddMonoidHom.mk' (fun h (i : T) => word h i) fun a b => funext fun i => add a b i) fun y =>
      (onto fun i => if hi : i ∈ T then y ⟨i, hi⟩ else 0).imp fun h same =>
        funext fun i => (same i i.2).trans (dite_eq_left i.2)
  have product : (unif H).pr (· ∈ X) ≤ ∏ i ∈ T, (unif β).pr (· ∈ S i) := by
    rw [← prod_coe_sort T, ← Law.pr_pi_forall (fun _ : T => unif β), ← unif_pi, ← uniform, law, Law.pr_map]
    exact Law.pr_mono _ fun h hh i => confined h hh i i.2
  have small : (L : ℝ) ^ #T * ∏ i ∈ T, (unif β).pr (· ∈ S i) ≤ 1 := by
    rw [← prod_const, ← prod_mul_distrib]
    refine prod_le_one₀ (fun i _ => mul_nonneg L.cast_nonneg (Law.pr_nonneg _ _)) fun i hi => ?_
    rw [pr_unif_mem, ← mul_div_assoc, div_le_one (Nat.cast_pos.2 Fintype.card_pos)]
    exact_mod_cast sparse i hi
  have := (mul_le_mul_of_nonneg_left product (by positivity)).trans small
  rw [pr_unif_mem, ← mul_div_assoc, div_le_one (Nat.cast_pos.2 Fintype.card_pos)] at this
  exact_mod_cast this

/-- The pigeonhole principle: if each label takes at most `n` values, all of them are constant on a large subset. -/
theorem exists_constant_labels [Fintype β] [Nonempty β] [DecidableEq β] (G : Finset H) (label : H → ι → β)
    {J : Finset ι} {n : ℕ} (few : ∀ i ∈ J, #(G.image (label · i)) ≤ n) :
    ∃ G' ⊆ G, #G ≤ n ^ #J * #G' ∧ ∀ i ∈ J, ∃ b, ∀ h ∈ G', label h i = b := by
  classical
  let labels (h : H) (i : J) := label h i
  have count : #(Fintype.piFinset fun i : J => G.image (label · i)) ≤ n ^ #J := by
    simpa using prod_le_pow_card univ _ n fun (i : J) _ => few i i.2
  obtain ⟨b, most⟩ := Finite.exists_max fun b => #{h ∈ G | labels h = b}
  refine ⟨{h ∈ G | labels h = b}, filter_subset _ _, ?_, fun i hi =>
    ⟨b ⟨i, hi⟩, fun h hh => congrFun (mem_filter.1 hh).2 ⟨i, hi⟩⟩⟩
  grw [← count, mul_comm]
  exact card_le_mul_card_image_of_maps_to (f := labels)
    (fun h hh => Fintype.mem_piFinset.2 fun i => mem_image_of_mem _ hh) _ fun b _ => most b

end ShamirLeakage.Affine
