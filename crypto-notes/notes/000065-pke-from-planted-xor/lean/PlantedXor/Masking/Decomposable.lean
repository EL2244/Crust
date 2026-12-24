import PlantedXor.Additive
import PlantedXor.Masking.Procedures
import Shared.LinearAlgebra.Rank

/-!
# Decompositions (Sections 3 and 11.2)

A family of secret matrices is *decomposable* if a masking procedure writes it as `Γ(key) + E`: a public linear function
of one short coefficient vector, plus an error of low rank. This file has the rules that need no assumption. Constant
factors in the length and in the rank are ignored, so a sum costs nothing.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter Finset

variable {D : ℕ} {α : Type} [Setting D α] {P S P₁ S₁ P₁' S₁' : α → Type} [∀ a, Coded (P a)] [∀ a, Coded (S a)]
  [∀ a, Coded (P₁ a)] [∀ a, Coded (S₁ a)] [∀ a, Coded (P₁' a)] [∀ a, Coded (S₁' a)]
  {J J' K A B A' B' : α → Type} [∀ a, Coded (J a)] [∀ a, Fintype (J a)] [∀ a, Coded (J' a)] [∀ a, Fintype (J' a)]
  [∀ a, Coded (K a)] [∀ a, Fintype (K a)] [∀ a, Coded (A a)] [∀ a, Fintype (A a)] [∀ a, Coded (B a)] [∀ a, Fintype (B a)]
  [∀ a, Coded (A' a)] [∀ a, Fintype (A' a)] [∀ a, Coded (B' a)] [∀ a, Fintype (B' a)]

/-- The family `M a p s`, which depends on public data `p` and a secret `s`, can be written as a combination of public
families `Γ k` by a secret vector of `O(q ^ κ)` bits, up to an error of rank `O(q ^ e)` in each member. -/
def Decomposable (M : ∀ a, P a → S a → J a → Matrix (A a) (B a) F2) (κ e : ℕ) : Prop :=
  ∃ L E : ℕ, Masking fun a p s (Γ : Fin (L * q a ^ κ) → J a → Matrix (A a) (B a) F2) (key : Fin (L * q a ^ κ) → F2) =>
    ∀ j, (M a p s j - ∑ k, key k • Γ k j).rank ≤ E * q a ^ e

namespace Decomposable
variable {M M' : ∀ a, P a → S a → J a → Matrix (A a) (B a) F2} {κ κ' e e' : ℕ}

/-- A family that is exactly linear in a short vector, which the paper calls *spanned*. -/
theorem linear (Γ : ∀ a, P a → K a → J a → Matrix (A a) (B a) F2) (key : ∀ a, P a → S a → K a → F2) (C : ℕ)
    (short : ∀ᶠ a in large α, Nat.card (K a) ≤ C * q a ^ κ)
    (eq : ∀ᶠ a in large α, ∀ p s j, M a p s j = ∑ k, key a p s k • Γ a p k j)
    (hΓ : Fast Γ := by fast) (hkey : Fast₂ key := by fast) (hK : Listed code K := by fast)
    (hV : PAdd code fun a => J a → Matrix (A a) (B a) F2 := by fast) : Decomposable M κ e := by
  obtain ⟨φ, hφ, inj⟩ := Listed.exists_injective_of_le (κ := fun a => Fin ((C + 1) * q a ^ κ)) hK (by ptime)
    (k := fun a => ⟨0, Nat.mul_pos C.succ_pos (Nat.pow_pos (q_pos a))⟩) (PTime.finMk (.const 0))
  have hφ := hφ.unlam
  refine ⟨C + 1, 0, .compute (fun a p i => ∑ k, if φ a k = i then Γ a p k else 0)
    (fun a p s i => ∑ k, if φ a k = i then key a p s k else 0) ?_⟩
  filter_upwards [short, eq] with a short eq p s j
  classical
  have inj := inj a (short.trans (by rw [Nat.card_fin]; exact Nat.mul_le_mul_right _ C.le_succ))
  have same : ∑ i, (∑ k, if φ a k = i then key a p s k else 0) • (∑ k, if φ a k = i then Γ a p k else 0) j =
      ∑ k, key a p s k • Γ a p k j := by
    simp only [Finset.sum_apply, Finset.smul_sum, ite_apply, Pi.zero_apply, smul_ite, smul_zero]
    rw [Finset.sum_comm]
    simp [inj.eq_iff]
  rw [same, eq, sub_self, Matrix.rank_zero]
  exact Nat.zero_le _

/-- **Continuing a procedure.** Run the procedure for `R`. If it brings `M` close to a decomposable family `N`, then `M` is
decomposable. -/
theorem after {R : ∀ a, P₁ a → S₁ a → P₁' a → S₁' a → Prop} (first : Masking R) (f : ∀ a, P a → P₁ a)
    (g : ∀ a, P a → S a → S₁ a) {N : ∀ a, P a × P₁' a → S a × S₁' a → J a → Matrix (A a) (B a) F2}
    (next : Decomposable N κ e) (C : ℕ)
    (close : ∀ᶠ a in large α, ∀ p s p₁ s₁, R a (f a p) (g a p s) p₁ s₁ →
      ∀ j, (M a p s j - N a (p, p₁) (s, s₁) j).rank ≤ C * q a ^ e)
    (hf : Fast f := by fast) (hg : Fast₂ g := by fast) : Decomposable M κ e := by
  obtain ⟨L, E, next⟩ := next
  refine ⟨L, C + E, first.andThen f g (next.mono (close.mono fun a close p s Γ key low hR j => ?_)) hf hg⟩
  grw [← sub_add_sub_cancel _ (N a p s j), Matrix.rank_add_le, close _ _ _ _ hR j, low j, add_mul]

/-- The same when the procedure writes `M` exactly as `N`. -/
theorem after_exact {R : ∀ a, P₁ a → S₁ a → P₁' a → S₁' a → Prop} (first : Masking R) (f : ∀ a, P a → P₁ a)
    (g : ∀ a, P a → S a → S₁ a) {N : ∀ a, P a × P₁' a → S a × S₁' a → J a → Matrix (A a) (B a) F2}
    (next : Decomposable N κ e)
    (eq : ∀ᶠ a in large α, ∀ p s p₁ s₁, R a (f a p) (g a p s) p₁ s₁ → ∀ j, M a p s j = N a (p, p₁) (s, s₁) j)
    (hf : Fast f := by fast) (hg : Fast₂ g := by fast) : Decomposable M κ e :=
  after first f g next 0 (eq.mono fun _ eq _ _ _ _ hR j => by simp [eq _ _ _ _ hR j]) hf hg

theorem congr (h : Decomposable M κ e) (eq : ∀ᶠ a in large α, ∀ p s j, M' a p s j = M a p s j) : Decomposable M' κ e :=
  let ⟨L, E, h⟩ := h
  ⟨L, E, h.mono (eq.mono fun _ eq p s _ _ low j => eq p s j ▸ low j)⟩

/-- The data may be computed. -/
theorem comap (h : Decomposable M κ e) (f : ∀ a, P₁ a → P a) (g : ∀ a, P₁ a → S₁ a → S a) (hf : Fast f := by fast)
    (hg : Fast₂ g := by fast) : Decomposable (fun a p s => M a (f a p) (g a p s)) κ e :=
  let ⟨L, E, h⟩ := h
  ⟨L, E, h.call f g (fun _ _ Γ => Γ) (fun _ _ _ _ key => key) (.of_forall fun _ _ _ _ _ low => low) hf hg⟩

/-- A public linear map may be applied, if it takes errors of low rank to errors of low rank. -/
theorem map (h : Decomposable M κ e)
    (T : ∀ a, P a → (J a → Matrix (A a) (B a) F2) → J' a → Matrix (A' a) (B' a) F2)
    (additive : ∀ a p U U' j, T a p (U + U') j = T a p U j + T a p U' j)
    (low : ∀ᶠ a in large α, ∀ C p U, (∀ j, (U j).rank ≤ C * q a ^ e) → ∀ j, (T a p U j).rank ≤ C * q a ^ e')
    (hT : Fast₂ T := by fast) : Decomposable (fun a p s => T a p (M a p s)) κ e' := by
  obtain ⟨L, E, h⟩ := h
  refine ⟨L, E, h.call (fun _ p => p) (fun _ _ s => s) (fun a p Γ k => T a p (Γ k)) (fun _ _ _ _ key => key)
    (low.mono fun a low p s Γ key close j => ?_)⟩
  have eq : T a p (M a p s - ∑ k, key k • Γ k) j = T a p (M a p s) j - ∑ k, key k • T a p (Γ k) j := by
    rw [eq_sub_iff_add_eq, ← map_combination (T a p · j) (additive a p · · j), ← additive, sub_add_cancel]
  exact (congrArg Matrix.rank eq).ge.trans (low E p _ (fun j => by simpa [Finset.sum_apply] using close j) j)

/-- Members may be selected, and multiplied by public matrices on both sides. -/
theorem sandwich (h : Decomposable M κ e) (σ : ∀ a, J' a → J a) (left : ∀ a, P a → J' a → Matrix (A' a) (A a) F2)
    (right : ∀ a, P a → J' a → Matrix (B a) (B' a) F2) (hσ : Fast σ := by fast) (hleft : Fast₂ left := by fast)
    (hright : Fast₂ right := by fast) (hJ' : Listed code J' := by fast) (hB : Listed code B := by fast)
    (hB' : Listed code B' := by fast) : Decomposable (fun a p s j => left a p j * M a p s (σ a j) * right a p j) κ e :=
  h.map (fun a p U j => left a p j * U (σ a j) * right a p j) (by simp [Matrix.mul_add, Matrix.add_mul])
    (.of_forall fun _ _ _ _ low _ => (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans (low _)))

/-- Members, rows and columns may be selected. -/
theorem submatrix (h : Decomposable M κ e) (σ : ∀ a, J' a → J a) (row : ∀ a, A' a → A a) (col : ∀ a, B' a → B a)
    (hσ : Fast σ := by fast) (hrow : Fast row := by fast) (hcol : Fast col := by fast) (hJ' : Listed code J' := by fast)
    (hA' : Listed code A' := by fast) (hB' : Listed code B' := by fast) :
    Decomposable (fun a p s j => (M a p s (σ a j)).submatrix (row a) (col a)) κ e :=
  h.map (fun a _ U j => (U (σ a j)).submatrix (row a) (col a)) (fun _ _ _ _ _ => rfl)
    (.of_forall fun _ _ _ _ low _ => (Matrix.rank_submatrix_le ..).trans (low _))

theorem mono (h : Decomposable M κ e) (longer : κ ≤ κ') (larger : e ≤ e')
    (hV : PAdd code fun a => J a → Matrix (A a) (B a) F2 := by fast) : Decomposable M κ' e' := by
  obtain ⟨L, E, h⟩ := h
  refine after h (fun _ p => p) (fun _ _ s => s)
    (linear (K := fun a => Fin (L * q a ^ κ)) (M := fun _ p s j => ∑ k, s.2 k • p.2 k j) (fun _ p => p.2)
      (fun _ _ s => s.2) L (.of_forall fun a => ?_) (.of_forall fun _ _ _ _ => by rfl)) E
    (.of_forall fun a _ _ _ _ low j => ?_)
  · grw [Nat.card_fin, q_pow_le a longer]
  · grw [low j, q_pow_le a larger]

/-- **(Sum)** The coefficient vectors are concatenated. -/
theorem add (h : Decomposable M κ e) (h' : Decomposable M' κ e)
    (hV : PAdd code fun a => J a → Matrix (A a) (B a) F2 := by fast) :
    Decomposable (fun a p s j => M a p s j + M' a p s j) κ e := by
  obtain ⟨L, E, h⟩ := h
  obtain ⟨L', E', h'⟩ := h'
  refine after (h.and h') (fun _ p => p) (fun _ _ s => s)
    (linear (M := fun _ p s j => ∑ k, s.2.1 k • p.2.1 k j + ∑ k, s.2.2 k • p.2.2 k j)
      (fun _ p k => Sum.elim p.2.1 p.2.2 k) (fun _ _ s k => Sum.elim s.2.1 s.2.2 k) (L + L')
      (.of_forall fun a => by simp [add_mul]) (.of_forall fun _ _ _ _ => by simp [Fintype.sum_sum_type])) (E + E')
    (.of_forall fun a p s Γ key low j => ?_)
  grw [add_sub_add_comm, Matrix.rank_add_le, low.1 j, low.2 j, add_mul]

/-- **(Product)** The coefficient vector is the tensor product of the two, and the errors only add up, since a matrix of
low rank times any matrix has low rank. -/
theorem mul {N : ∀ a, P a → S a → J a → Matrix (B a) (B' a) F2} (h : Decomposable M κ e) (h' : Decomposable N κ' e)
    (hJ : Listed code J := by fast) (hA : Listed code A := by fast) (hB' : Listed code B' := by fast) :
    Decomposable (fun a p s j => M a p s j * N a p s j) (κ + κ') e := by
  obtain ⟨L, E, h⟩ := h
  obtain ⟨L', E', h'⟩ := h'
  refine after (h.and h') (fun _ p => p) (fun _ _ s => s)
    (linear (K := fun a => Fin (L * q a ^ κ) × Fin (L' * q a ^ κ'))
      (M := fun _ p s j => (∑ k, s.2.1 k • p.2.1 k j) * ∑ k, s.2.2 k • p.2.2 k j)
      (fun _ p k j => p.2.1 k.1 j * p.2.2 k.2 j) (fun _ _ s k => s.2.1 k.1 * s.2.2 k.2) (L * L')
      (.of_forall fun a => by rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, pow_add, mul_mul_mul_comm])
      (.of_forall fun _ _ _ _ => by
        rw [Matrix.sum_mul, Fintype.sum_prod_type]
        simp only [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm])) (E + E')
    (.of_forall fun a p s Γ key low j => ?_)
  rw [← sub_add_sub_cancel _ ((∑ k, key.1 k • Γ.1 k j) * N a p s j), ← Matrix.sub_mul, ← Matrix.mul_sub]
  grw [Matrix.rank_add_le, Matrix.rank_mul_le_left, Matrix.rank_mul_le_right, low.1 j, low.2 j, add_mul]

end Decomposable

/-- The paper's space `𝒱`: families of `q ^ d` square matrices of side `q ^ l`. -/
abbrev Family (d l : ℕ) (a : α) : Type := Fin (q a ^ d) → Square (q a ^ l)

/-- The conclusion of Proposition 14.4: *every* such family can be decomposed, with a coefficient vector of `O(q ^ κ)`
bits and errors of rank `O(q ^ e)`. -/
def AllDecomposable (α : Type) [Setting D α] (d l κ e : ℕ) : Prop :=
  Decomposable (fun (a : α) (_ : Unit) (U : Family d l a) => U) κ e

end PlantedXor
