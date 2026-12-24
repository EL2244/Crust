import Shared.Complexity.Bits.Degree

/-!
# Evaluating a polynomial on ciphertexts (Proposition 13.2, Step 3)

A value `D a b` is encrypted as the square matrix `P a b + D a b • I`, whose rows and columns are numbered like the
members of a family. As in the homomorphic encryption of Gentry, Sahai and Waters, a polynomial whose coefficients are
families can be evaluated on these matrices. The result differs from the true value by one term for each variable of a
monomial, and in each of these terms the number of the member occurs only in a pad.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity

namespace Shortening
variable {X A B J : Type} [Fintype B] [Fintype J]

/-- The vector `∑ b, Φ (a 0) (b 0) ⋯ Φ (a (N - 1)) (b (N - 1)) (C b)`, where the matrix `Φ a b` has the entries
`Φ a j (j', b)`. -/
def evaluate (Φ : A → J → J × B → F2) : ∀ N, ((Fin N → B) → J → F2) → (Fin N → A) → J → F2
  | 0, C, _, j => ∑ b, C b j
  | N + 1, C, a, j => ∑ p, Φ (a 0) j p * evaluate Φ N (fun b => C (Fin.cons p.2 b)) (fun t => a t.succ) p.1

theorem degLE_evaluate [Bits X] {Φ : X → A → J → J × B → F2} (hΦ : ∀ a j p, DegLE (fun x => Φ x a j p) 1) :
    ∀ (N : ℕ) (C : X → (Fin N → B) → J → F2), (∀ b j, DegLE (fun x => C x b j) 1) →
      ∀ a j, DegLE (fun x => evaluate (Φ x) N (C x) a j) (N + 1)
  | 0, _, hC, _, j => DegLE.sum _ fun b _ => hC b j
  | N + 1, C, hC, a, j => DegLE.sum _ fun p _ =>
    ((hΦ (a 0) j p).mul (degLE_evaluate hΦ N (fun x b => C x (Fin.cons p.2 b)) (fun _ _ => hC _ _)
      (fun t => a t.succ) p.1)).mono (by omega)

variable [DecidableEq J]

/-- The encryptions of the values `D` under the pads `P`. -/
def ciphertexts (P : A → J → J × B → F2) (D : A → B → F2) : A → J → J × B → F2 :=
  fun a j p => P a j p + if j = p.1 then D a p.2 else 0

theorem ciphertexts_mul (P : A → J → J × B → F2) (D : A → B → F2) (a : A) (j : J) (v : J × B → F2) :
    ∑ p, ciphertexts P D a j p * v p = ∑ p, P a j p * v p + ∑ b, D a b * v (j, b) := by
  simp [ciphertexts, add_mul, Finset.sum_add_distrib, Fintype.sum_prod_type]

/-- **The telescoping sum.** In term `t` of the difference, `j` and `a t` occur only in the pad. -/
theorem telescope (P : A → J → J × B → F2) (D : A → B → F2) (N : ℕ) (C : (Fin N → B) → J → F2) :
    ∃ Y : ∀ t : Fin N, J × B → ({i // i ≠ t} → A) → F2, ∀ a j, evaluate (ciphertexts P D) N C a j =
      ∑ b : Fin N → B, (∏ t, D (a t) (b t)) * C b j + ∑ t, ∑ p, P (a t) j p * Y t p fun i => a i := by
  induction N with
  | zero => exact ⟨fun _ => 0, by simp [evaluate]⟩
  | succ N ih =>
    choose Y hY using fun b₀ : B => ih fun b => C (Fin.cons b₀ b)
    refine ⟨Fin.cases (motive := fun t => J × B → ({i // i ≠ t} → A) → F2)
      (fun p a => evaluate (ciphertexts P D) N (fun b => C (Fin.cons p.2 b)) (fun i => a ⟨i.succ, i.succ_ne_zero⟩) p.1)
      (fun t p a => ∑ b₀, D (a ⟨0, t.succ_ne_zero.symm⟩) b₀ *
        Y b₀ t p fun i => a ⟨i.1.succ, fun e => i.2 (Fin.succ_inj.1 e)⟩), fun a j => ?_⟩
    have first : ∑ b : Fin (N + 1) → B, (∏ t, D (a t) (b t)) * C b j =
        ∑ b₀, D (a 0) b₀ * ∑ b : Fin N → B, (∏ t : Fin N, D (a t.succ) (b t)) * C (Fin.cons b₀ b) j := by
      rw [← (Fin.consEquiv fun _ => B).sum_comp, Fintype.sum_prod_type]
      simp only [Finset.mul_sum, Fin.prod_univ_succ, mul_assoc]
      rfl
    have others : ∑ t : Fin N, ∑ p, P (a t.succ) j p * ∑ b₀, D (a 0) b₀ * Y b₀ t p (fun i => a i.1.succ) =
        ∑ b₀, D (a 0) b₀ * ∑ t : Fin N, ∑ p, P (a t.succ) j p * Y b₀ t p fun i => a i.1.succ := by
      simp only [Finset.mul_sum, mul_left_comm (D _ _)]
      exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
    rw [evaluate, ciphertexts_mul, first, Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ]
    rw [others, add_left_comm, add_right_inj, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b₀ _ => by rw [hY, mul_add]

end Shortening

end BeyondAlekhnovich
