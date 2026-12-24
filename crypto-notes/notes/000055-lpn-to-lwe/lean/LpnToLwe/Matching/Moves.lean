import Mathlib

/-!
# Deriving every vector from a small set

Let `L` be a finite extension of the field `K`. A *move* goes from the quadric `z = u₁ v₁ - u₂ v₂` to the whole of `L⁵`:
a set that contains an affine image of the quadric gains the image of the whole space. The matching reader needs a
small set of vectors from which any one vector can be derived in few moves.
-/

noncomputable section
namespace LpnToLwe.Matching
open Finset Module

/-- The space `L⁵`, with the coordinates `(u, v, z)`. -/
abbrev Ambient (L : Type) : Type := (L × L) × (L × L) × L

variable {K L V W ι : Type} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W]

/-- The point of the quadric above `(u, v)`. -/
def quadric (u v : L × L) : Ambient L := (u, v, u.1 * v.1 - u.2 * v.2)

omit [Field L] in
theorem card_ambient [Fintype L] : Fintype.card (Ambient L) = Fintype.card L ^ 5 := by
  simp only [Fintype.card_prod]; ring

variable (K L) in
/-- **Definition 16.2.** `Derives K L A X n Z`: at most `n` moves, whose linear parts have their images in `A`, lead
from the set `X` to a set that contains `Z`. -/
inductive Derives (A : Set V) : Set V → ℕ → Set V → Prop
  | done {X Z : Set V} {n : ℕ} : Z ⊆ X → Derives A X n Z
  | move {X Z : Set V} {n : ℕ} (b : V) (ψ : Ambient L →ₗ[K] V) : (∀ w, ψ w ∈ A) → (∀ u v, b + ψ (quadric u v) ∈ X) →
      Derives A (X ∪ Set.range (b + ψ ·)) n Z → Derives A X (n + 1) Z

namespace Derives
variable {A X X' Z Z' : Set V} {m n : ℕ}

theorem mono (h : Derives K L A X m Z) (hX : X ⊆ X') (le : m ≤ n) (hZ : Z' ⊆ X' ∪ Z) : Derives K L A X' n Z' := by
  induction h generalizing X' n with
  | done sub => exact done (hZ.trans (Set.union_subset subset_rfl (sub.trans hX)))
  | move b ψ linear applies _ ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact move b ψ linear (fun u v => hX (applies u v)) (ih (Set.union_subset_union_left _ hX) (by omega)
      (hZ.trans (Set.union_subset_union_left _ Set.subset_union_left)))

theorem trans (h : Derives K L A X m Z) (h' : Derives K L A Z n Z') : Derives K L A X (n + m) Z' := by
  induction h with
  | done sub => exact h'.mono sub (by omega) Set.subset_union_right
  | move b ψ linear applies _ ih => exact move b ψ linear applies (ih h')

/-- Many vectors, one after another. -/
theorem all (s : Finset ι) (a : ι → V) (h : ∀ i ∈ s, Derives K L A X n {a i}) : Derives K L A X (#s * n) (a '' s) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact done (by simp)
  | insert i s hi ih =>
    rw [forall_mem_insert] at h
    rw [card_insert_of_notMem hi, Nat.succ_mul, coe_insert, Set.image_insert_eq, Set.insert_eq]
    exact (h.1.mono subset_rfl le_rfl subset_rfl).trans
      ((ih h.2).mono Set.subset_union_left le_rfl (Set.union_subset_union_left _ Set.subset_union_right))

/-- **Lemma 16.3.** An affine map carries a derivation to another space. -/
theorem carry {A' X' : Set W} (h : Derives K L A X n Z) (b : W) (θ : V →ₗ[K] W) (hA : ∀ a ∈ A, θ a ∈ A')
    (hX : ∀ a ∈ X, b + θ a ∈ X') {a : V} (ha : a ∈ Z) : Derives K L A' X' n {b + θ a} := by
  induction h generalizing X' with
  | done sub => exact done (Set.singleton_subset_iff.2 (hX a (sub ha)))
  | move b' ψ linear applies _ ih =>
    refine move (b + θ b') (θ ∘ₗ ψ) (fun w => hA _ (linear w))
      (fun u v => by simpa [add_assoc] using hX _ (applies u v)) (ih ?_ ha)
    rintro a (old | ⟨w, rfl⟩)
    exacts [.inl (hX a old), .inr ⟨w, by simp [add_assoc]⟩]

end Derives

variable (K L V) in
/-- The paper's `ν(dim V) ≤ N`: from some set of at most `N` vectors, each vector is derived in at most `N` moves. -/
def Derivable (N : ℕ) : Prop := ∃ A : Finset V, A.Nonempty ∧ #A ≤ N ∧ ∀ a : V, Derives K L A A N {a}

namespace Derivable
variable {N N' : ℕ}

theorem of_card [Fintype V] : Derivable K L V (Fintype.card V) :=
  ⟨univ, univ_nonempty, le_rfl, fun _ => .done (by simp)⟩

theorem le (h : Derivable K L V N) (le : N ≤ N') : Derivable K L V N' :=
  let ⟨A, nonempty, card, derives⟩ := h
  ⟨A, nonempty, card.trans le, fun a => (derives a).mono subset_rfl le Set.subset_union_right⟩

/-- The function `ν` is non-decreasing. -/
theorem of_finrank_le [Module.Finite K V] [Module.Finite K W] (h : Derivable K L V N)
    (le : finrank K W ≤ finrank K V) : Derivable K L W N := by
  classical
  obtain ⟨f, injective⟩ := finrank_le_iff_exists_linearMap.1 le
  obtain ⟨θ, inverse⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 injective)
  have onto := LinearMap.surjective_of_comp_eq_id f θ inverse
  obtain ⟨A, nonempty, card, derives⟩ := h
  refine ⟨A.image θ, nonempty.image _, card_image_le.trans card, onto.forall.2 fun a => ?_⟩
  rw [← zero_add (θ a)]
  exact (derives a).carry 0 θ (fun _ => mem_image_of_mem θ)
    (fun _ h => (zero_add (θ _)).symm ▸ mem_image_of_mem θ h) rfl

end Derivable
end LpnToLwe.Matching
