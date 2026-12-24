import SumsOfProducts.Tools.ShortSums

/-!
# Rewriting as a short sum

The second step rewrites a product again and again, each time as a short sum of products of another kind. For sets of
functions, `𝒜 * ℬ` is the set of the products of a member of each, with no sums allowed. The arrow `𝒜 ⇝[c] ℬ` says that
every member of `𝒜` is a sum of at most `2 ^ c` members of `ℬ`. The costs `c` add up like the lengths of messages.
-/

noncomputable section

namespace SumsOfProducts.Blocks

open scoped Pointwise

variable {R ι : Type} [CommRing R] {𝒜 𝒜' ℬ ℬ' 𝒞 : Set R} {c c' : ℕ}

/-- Every member of `𝒜` is a sum of at most `2 ^ c` members of `ℬ`. -/
def Rewrites (c : ℕ) (𝒜 ℬ : Set R) : Prop := ∀ f ∈ 𝒜, f ∈ sumsOf (2 ^ c) ℬ

@[inherit_doc] scoped notation:50 𝒜:51 " ⇝[" c "] " ℬ:51 => Rewrites c 𝒜 ℬ

namespace Rewrites

theorem of_subset (h : 𝒜 ⊆ ℬ) : 𝒜 ⇝[c] ℬ := fun _ hf => subset_sumsOf (Nat.two_pow_pos c) (h hf)

theorem refl : 𝒜 ⇝[c] 𝒜 := of_subset fun _ h => h

theorem mono (h : 𝒜 ⇝[c] ℬ) (hc : c ≤ c') : 𝒜 ⇝[c'] ℬ :=
  fun f hf => sumsOf_mono (Nat.pow_le_pow_right Nat.two_pos hc) (fun _ h => h) (h f hf)

theorem mono_left (h : 𝒜 ⇝[c] ℬ) (h𝒜 : 𝒜' ⊆ 𝒜) : 𝒜' ⇝[c] ℬ := fun f hf => h f (h𝒜 hf)

theorem mono_right (h : 𝒜 ⇝[c] ℬ) (hℬ : ℬ ⊆ ℬ') : 𝒜 ⇝[c] ℬ' := fun f hf => sumsOf_mono le_rfl hℬ (h f hf)

theorem trans (h : 𝒜 ⇝[c] ℬ) (h' : ℬ ⇝[c'] 𝒞) : 𝒜 ⇝[c + c'] 𝒞 := fun f hf => by
  rw [pow_add]
  exact sumsOf_trans (h f hf) fun g hg => h' g hg

theorem mul (h : 𝒜 ⇝[c] ℬ) (h' : 𝒜' ⇝[c'] ℬ') : 𝒜 * 𝒜' ⇝[c + c'] ℬ * ℬ' := by
  rintro _ ⟨f, hf, g, hg, rfl⟩
  rw [pow_add]
  exact mul_mem_sumsOf (h f hf) (h' g hg) fun a ha b hb => ⟨a, ha, b, hb, rfl⟩

theorem mul_right (h : 𝒜 ⇝[c] ℬ) (𝒞 : Set R) : 𝒜 * 𝒞 ⇝[c] ℬ * 𝒞 := h.mul (refl (c := 0))

theorem mul_left (h : 𝒜 ⇝[c] ℬ) (𝒞 : Set R) : 𝒞 * 𝒜 ⇝[c] 𝒞 * ℬ := ((refl (c := 0)).mul h).mono (by omega)

theorem prod {s : Finset ι} {𝒜 ℬ : ι → Set R} (h : ∀ i ∈ s, 𝒜 i ⇝[c] ℬ i) :
    (∏ i ∈ s, 𝒜 i) ⇝[s.card * c] ∏ i ∈ s, ℬ i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact refl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

end Rewrites

theorem prod_subset_submonoid {M : Submonoid R} {s : Finset ι} {𝒜 : ι → Set R} (h : ∀ i, 𝒜 i ⊆ M) :
    ∏ i ∈ s, 𝒜 i ⊆ M :=
  Finset.prod_induction 𝒜 (· ⊆ (M : Set R)) (fun _ _ => Submonoid.mul_subset) (Set.singleton_subset_iff.2 M.one_mem)
    fun i _ => h i

end SumsOfProducts.Blocks
