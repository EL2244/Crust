import PlantedXor.Masking.Decomposable
import Shared.LinearAlgebra.RankBlocks

/-! # Spare digits

In `M ⊗ I` the digits of `I` are *spare*. Only their number matters, and one can always add more. -/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter Finset
open scoped Kronecker

variable {D : ℕ} {α : Type} [Setting D α] {P S J A B I I' : α → Type} [∀ a, Coded (P a)] [∀ a, Coded (S a)]
  [∀ a, Coded (J a)] [∀ a, Fintype (J a)] [∀ a, Coded (A a)] [∀ a, Fintype (A a)] [∀ a, Coded (B a)] [∀ a, Fintype (B a)]
  [∀ a, Coded (I a)] [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)] [∀ a, Coded (I' a)] [∀ a, Fintype (I' a)]
  [∀ a, DecidableEq (I' a)] {M : ∀ a, P a → S a → J a → Matrix (A a) (B a) F2} {κ w e e' ι ι' : ℕ}

variable (J A B I) in
/-- Given the spare digits of `I`, a coefficient vector indexed by `K` can be replaced by one of `O(q ^ w)` bits, at the
price of errors of rank `O(q ^ e)`. -/
abbrev Shortens (K : α → Type) [∀ a, Coded (K a)] [∀ a, Fintype (K a)] (w e : ℕ) : Prop :=
  Decomposable (fun a (Γ : K a → J a → Matrix (A a) (B a) F2) (key : K a → F2) j =>
    (∑ k, key k • Γ k j) ⊗ₖ (1 : Matrix (I a) (I a) F2)) w e

namespace Decomposable

/-- Adding spare digits leaves the relative rank of the error as it is. -/
theorem add_spare (h : Decomposable M κ e) (hJ : Listed code J) (hA : Listed code A) (hB : Listed code B) (hI : Sized I ι)
    (le : e + ι ≤ e') : Decomposable (fun a p s j => M a p s j ⊗ₖ (1 : Matrix (I a) (I a) F2)) κ e' := by
  have listed := hI.listed
  refine h.map (fun a _ U j => U j ⊗ₖ (1 : Matrix (I a) (I a) F2)) (fun _ _ _ _ _ => Matrix.add_kronecker _ _ _) ?_
  filter_upwards [hI.card_le] with a card C _ U low j
  grw [Matrix.rank_kronecker, Matrix.rank_one, Fintype.card_eq_nat_card, low j, card, mul_assoc, ← pow_add, q_pow_le a le]

/-- A smaller identity matrix is a submatrix of a larger one. -/
theorem fewer_spare (h : Decomposable (fun a p s j => M a p s j ⊗ₖ (1 : Matrix (I' a) (I' a) F2)) κ e) (hJ : Listed code J)
    (hA : Listed code A) (hB : Listed code B) (hI : Sized I ι) (hI' : Listed code I')
    (many : ∀ a, q a ^ ι ≤ Nat.card (I' a)) :
    Decomposable (fun a p s j => M a p s j ⊗ₖ (1 : Matrix (I a) (I a) F2)) κ e := by
  have listed := hI.listed
  obtain ⟨φ, hφ, inj⟩ : ∃ φ : ∀ a, I a → I' a, Fast φ ∧ ∀ᶠ a in large α, Function.Injective (φ a) := by
    obtain ⟨φ, hφ, inj⟩ := hI.exists_injective
    obtain ⟨ψ, hψ⟩ := (Sized.digits ι).listed.exists_embedding hI' fun a => (Nat.card_fin _).trans_le (many a)
    exact ⟨fun a i => ψ a (φ a i), PTime.substAlong (f := fun a i => ψ a i) hψ.unlam Sigma.fst ptree_ext hφ,
      inj.mono fun a inj => (ψ a).injective.comp inj⟩
  refine (h.submatrix (fun _ j => j) (fun a (i : A a × I a) => (i.1, φ a i.2))
    fun a (i : B a × I a) => (i.1, φ a i.2)).congr ?_
  filter_upwards [inj] with a inj p s j
  exact Matrix.ext fun x y => by simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, inj.eq_iff]

/-- Two groups of spare digits are one group. -/
theorem merge_spare
    (h : Decomposable (fun a p s j => M a p s j ⊗ₖ (1 : Square (q a ^ ι)) ⊗ₖ (1 : Square (q a ^ ι'))) κ e)
    (hJ : Listed code J) (hA : Listed code A) (hB : Listed code B) (hI : Sized I (ι + ι')) :
    Decomposable (fun a p s j => M a p s j ⊗ₖ (1 : Matrix (I a) (I a) F2)) κ e := by
  refine fewer_spare (I' := fun a => Fin (q a ^ ι) × Fin (q a ^ ι')) ?_ hJ hA hB hI (by ptime) (by simp [pow_add])
  refine (h.submatrix (fun _ j => j) (fun a (i : A a × Fin (q a ^ ι) × Fin (q a ^ ι')) => ((i.1, i.2.1), i.2.2))
    fun a (i : B a × Fin (q a ^ ι) × Fin (q a ^ ι')) => ((i.1, i.2.1), i.2.2)).congr (.of_forall fun a p s j => ?_)
  rw [← Matrix.one_kronecker_one]
  exact Matrix.ext fun x y => (mul_assoc _ _ _).symm

/-- Shortening applies to a family that already has an error. -/
theorem shorten_by (h : Decomposable M κ e) (hI : Sized I ι) (le : e + ι ≤ e')
    (shortens : ∀ L : ℕ, Shortens J A B I (fun a => Fin (L * q a ^ κ)) w e') :
    Decomposable (fun a p s j => M a p s j ⊗ₖ (1 : Matrix (I a) (I a) F2)) w e' := by
  obtain ⟨L, E, h⟩ := h
  refine after h (fun _ p => p) (fun _ _ s => s) (comap (shortens L) (fun _ p => p.2) fun _ _ s => s.2) E ?_
  filter_upwards [hI.card_le] with a card p s Γ key low j
  have error : M a p s j ⊗ₖ (1 : Matrix (I a) (I a) F2) - (∑ k, key k • Γ k j) ⊗ₖ (1 : Matrix (I a) (I a) F2) =
      (M a p s j - ∑ k, key k • Γ k j) ⊗ₖ (1 : Matrix (I a) (I a) F2) := Matrix.ext fun _ _ => (sub_mul _ _ _).symm
  rw [error]
  grw [Matrix.rank_kronecker, Matrix.rank_one, Fintype.card_eq_nat_card, low j, card, mul_assoc, ← pow_add, q_pow_le a le]

end Decomposable
end PlantedXor
