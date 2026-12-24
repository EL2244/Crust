import Mathlib

/-! # Sumsets: Ruzsa's counting argument, and the Plünnecke–Ruzsa inequality with a real constant -/

namespace Finset

open Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A B : Finset G} {K : ℝ}

/-- Ruzsa's counting argument: `S` is small if each of its elements has `#B` representations as `f t` with `t ∈ T`. -/
theorem card_mul_card_le_of_representations {α β γ : Type*} {S : Finset γ} {B : Finset α} {T : Finset β} (f : β → γ)
    (h : ∀ x ∈ S, ∃ g : α → β, Function.Injective g ∧ ∀ b ∈ B, g b ∈ T ∧ f (g b) = x) : #S * #B ≤ #T := by
  classical
  calc #S * #B = ∑ _x ∈ S, #B := by simp
    _ ≤ ∑ x ∈ S, #{t ∈ T | f t = x} := sum_le_sum fun x hx => by
      obtain ⟨g, inj, hg⟩ := h x hx
      exact card_le_card_of_injOn g (fun b hb => mem_filter.2 (hg b hb)) inj.injOn
    _ ≤ #T := (sum_card_fiberwise_eq_card_filter T S f).trans_le (card_filter_le _ _)

/-- Ruzsa's triangle inequality, for a sum. -/
theorem card_add_mul_le_card_sub_mul_card_add (A B C : Finset G) : #(A + C) * #B ≤ #(A - B) * #(B + C) := by
  rw [mul_comm, ← card_neg (A - B), neg_sub]
  exact ruzsa_triangle_inequality_add_sub_add A B C

private theorem le_pow_mul_of_ratio {x y a k : ℕ} (ha : 0 < a) (hx : x ≤ (y / a : ℚ≥0) ^ k * a) (hy : y ≤ K * a) :
    x ≤ K ^ k * a := by
  have h := (NNRat.cast_le (K := ℝ)).2 hx
  push_cast at h
  refine h.trans ?_
  gcongr
  exact (div_le_iff₀ (Nat.cast_pos.2 ha)).2 hy

/-- **The Plünnecke–Ruzsa inequality.** -/
theorem pluennecke_ruzsa (hA : A.Nonempty) (h : #(A + B) ≤ K * #A) (m n : ℕ) :
    #(m • B - n • B) ≤ K ^ (m + n) * #A :=
  le_pow_mul_of_ratio hA.card_pos (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA B m n) h

/-- **The Plünnecke–Ruzsa inequality**, from a small set of differences. -/
theorem pluennecke_ruzsa_of_sub (hA : A.Nonempty) (h : #(B - A) ≤ K * #A) (m n : ℕ) :
    #(m • B - n • B) ≤ K ^ (m + n) * #A := by
  rw [← card_neg (B - A), neg_sub] at h
  exact le_pow_mul_of_ratio hA.card_pos (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hA B m n) h

end Finset
