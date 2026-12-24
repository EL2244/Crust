import PlantedXor.IdentityFactor.Computation
import PlantedXor.IdentityFactor.NewPad
import PlantedXor.Masking.Decomposable

/-!
# A pad for tall matrices (Lemma 14.2)

A decomposition of `U ⊗ I` gives a new one-time pad. Masking a tall secret matrix with it exchanges that matrix for a
shorter one and a vector, and there is no error at all.
-/

noncomputable section
namespace PlantedXor.IdentityFactor
open Complexity Cryptography Filter
open scoped Kronecker
open Fintype (card)

set_option synthInstance.maxSize 2048

/-- The public data of a masked family: the masked matrices, and the lists that span the factors `G` and `G'`. -/
abbrev PadPublic (K J A B T X : Type) : Type := (J → Matrix A B F2) × (K → J → Matrix A T F2 × Matrix A (X × B) F2)

/-- Its secrets: one coefficient vector, and for each member the matrix `T'` and the vector `x`. -/
abbrev PadSecret (K J B T X : Type) : Type := (K → F2) × (J → Matrix T B F2 × (X → F2))

/-- The family that these data describe. -/
def unmask {K J A B T X : Type} [Fintype K] [Fintype B] [Fintype T] [Fintype X] [DecidableEq B] (p : PadPublic K J A B T X)
    (s : PadSecret K J B T X) (j : J) : Matrix A B F2 := p.1 j + evalPad (∑ k, s.1 k • p.2 k j) (s.2 j)

variable {D : ℕ} {α : Type} [Setting D α] {J A B H T O : α → Type} [∀ a, Coded (J a)] [∀ a, Coded (A a)] [∀ a, Coded (B a)]
  [∀ a, Coded (H a)] [∀ a, Coded (T a)] [∀ a, Coded (O a)] [∀ a, Fintype (J a)] [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, Fintype (H a)] [∀ a, Fintype (T a)] [∀ a, Fintype (O a)] [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
  [∀ a, DecidableEq (H a)] [∀ a, DecidableEq (T a)] [∀ a, DecidableEq (O a)] {κ ν ω : ℕ}

/-- The sizes in Lemma 14.1, for an error of rank `C * q ^ ν` per copy and the failure probability `2 ^ (-q)`. -/
theorem subspace_is_wide {q C : ℕ} (large : 2 * C + 3 ≤ q) (few : 2 * (ω + 2) ≤ ν) :
    (2 * C + 1) * q ^ ν + (q ^ (ω + 2) * q ^ (ω + 2) + q) ≤ q ^ (ν + 1) := by
  have square : q ^ (ω + 2) * q ^ (ω + 2) ≤ q ^ ν := by rw [← pow_add]; gcongr <;> omega
  have one : q ≤ q ^ ν := Nat.le_self_pow (by omega) q
  calc _ ≤ (2 * C + 1) * q ^ ν + (q ^ ν + q ^ ν) := by omega
    _ = q ^ ν * (2 * C + 3) := by ring
    _ ≤ q ^ (ν + 1) := Nat.mul_le_mul_left _ large

theorem copies_are_many {q : ℕ} (large : 4 ≤ q) : 2 * (q ^ (ω + 1) + q) ≤ q ^ (ω + 2) := by
  have one : q ≤ q ^ (ω + 1) := Nat.le_self_pow (by omega) q
  calc _ ≤ q ^ (ω + 1) * 4 := by omega
    _ ≤ q ^ (ω + 2) := Nat.mul_le_mul_left _ large

/-- **Lemma 14.2.** Suppose that `q ^ (ω + 2)` copies of any family can be decomposed, with an error of rank `O(q ^ ν)` per
copy. Then a family of matrices with rows `A × H` can be masked so that only matrices with rows `T × O` remain secret. -/
theorem tall_pad (hJ : Listed code J) (hA : Listed code A) (hB : Listed code B) (hH : Listed code H) (hT : Listed code T)
    (hO : Listed code O) (groups : ∀ a, card (H a) = q a ^ (ω + 1)) (copies : ∀ a, card (O a) = q a ^ (ω + 2))
    (subspace : ∀ a, card (T a) = q a ^ (ν + 1)) (few : 2 * (ω + 2) ≤ ν)
    (h : Decomposable (fun a (_ : Unit) (U : J a → Matrix (A a) (T a ⊕ B a × H a) F2) j =>
      U j ⊗ₖ (1 : Matrix (O a) (O a) F2)) κ (ν + (ω + 2))) :
    ∃ L : ℕ, Masking fun a (_ : Unit) (M : J a → Matrix (A a × H a) (B a) F2)
      (p : PadPublic (Option (Fin (L * q a ^ κ))) (J a) (A a × H a) (B a) (T a × O a) (H a × O a)) s => M = unmask p s := by
  obtain ⟨L, C, h⟩ := h
  have masked := h.asPad (Ω := fun a => (T a → B a × H a → F2) × Matrix (H a) (O a) F2)
    (fun _ seed U j => revealed seed.1 (U j)) (fun _ U j => stacked (U j))
    (fun _ seed U Γ key j => evalPad (factors seed (revealed seed.1 (U j)) (∑ k, key k • Γ k j))
      (secrets seed (U j) (∑ k, key k • Γ k j)))
    (fun a seed => revealed_stacked_bijective (J a) seed.1) (N := fun a => card (J a) * 2) (PTime.pbound (by fast)) (by
      filter_upwards [eventually_le_q (2 * C + 4)] with a large U Γ key low
      have each (j : J a) := pr_unsolvable (U j ⊗ₖ (1 : Matrix (O a) (O a) F2) - ∑ k, key k • Γ k j)
        (s := (2 * C + 1) * q a ^ ν) (n := q a) (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (q_pos a)))
        (by rw [copies, mul_assoc, ← pow_add, add_mul, mul_assoc]; have := low j; omega)
        (by rw [copies, subspace]; exact subspace_is_wide (by omega) few)
        (by rw [copies, groups]; exact copies_are_many (by omega))
      refine (Law.pr_mono _ fun seed ne => ?_).trans
        ((Law.pr_exists_le_card_mul_const _ each).trans_eq (by push_cast; ring))
      exact not_forall.1 fun good => ne (funext fun j => evalPad_secrets (good j)))
  refine ⟨L, masked.call (fun _ p => p) (fun _ _ M => M)
    (fun _ _ c => (c.2.2, fun k j => k.elim (factors c.1.1 (c.2.1 j) 0) fun k => factors c.1.1 0 (c.1.2 k j)))
    (fun _ _ c _ s => (fun k => k.elim 1 fun k => s.2 k, fun j => secrets c.1.1 (s.1 j) (∑ k, s.2 k • c.1.2 k j)))
    (.of_forall ?_)⟩
  rintro a _ M ⟨⟨seed, Γ⟩, R, c⟩ ⟨U, key⟩ ⟨hR, hM⟩
  dsimp only at hR hM
  subst hR hM
  funext j
  have spanned := map_combination (s := .univ) (factors seed (0 : Matrix (A a) (T a) F2))
    (fun Z Z' => by rw [← factors_add, add_zero]) key fun k => Γ k j
  simp only [unmask, Pi.add_apply, Fintype.sum_option, Option.elim, one_smul, ← spanned, ← factors_add, add_zero, zero_add]

end PlantedXor.IdentityFactor
