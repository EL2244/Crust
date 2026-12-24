import EKEX.Masks.Core
import EKEX.Masks.Core.Mixing

/-! # The three kinds of round in which the marked coordinates mix the frames -/

noncomputable section
namespace EKEX.Masks
open Geometry
variable {p : ℕ} [Modulus p] {O : Observers} {T τ ε : ℝ} {N h j q s : ℕ}

/-- While the rate is below one half, Eve sees most of Bob's new coordinates only through the sums of pairs. -/
theorem SmallIfMixed.of_sums (small : SmallIfMixed p O T N h j (forgetting p (j - 2 * q) q) τ ε)
    (sizes : 2 * q + 2 ≤ j ∧ 9 ≤ j ∧ j + 65 ≤ h ∧ j + 2 ≤ N) : O.Unmatchable p T N h j q τ ε := by
  refine ⟨small.1, small.2.1, fun I _ A₀ f o o' pair ρ hI few d ho₀ ho₀' ne marked reads => ?_⟩
  obtain ⟨A, sub, card, ho, ho'⟩ := exists_marked few (by omega) ho₀ ho₀'
  exact small.2.2 I A f o o' ρ hI card (d.mono le_rfl sub) ho ho' ne
    (mixes_of_sums (fun k => sub (marked k)) (by omega) (by omega) (by omega) (by omega) reads)

/-- At the rate one half the code is self-dual. -/
theorem SmallIfMixed.of_selfDual (small : SmallIfMixed p O T N h j 0 τ ε) (half : 2 * h = N) (room : j + 2 ≤ N) :
    O.Unmatchable p T N h j q τ ε := by
  refine ⟨small.1, small.2.1, fun I _ A₀ f o o' _ ρ hI few d ho₀ ho₀' ne _ _ => ?_⟩
  obtain ⟨A, sub, card, ho, ho'⟩ := exists_marked few (by omega) ho₀ ho₀'
  exact small.2.2 I A f o o' ρ hI card (d.mono le_rfl sub) ho ho' ne (mixes_of_selfDual (by omega) _)

/-- Otherwise we can start from a code with `s` more marked coordinates, and shorten it. -/
theorem SmallIfMixed.of_shortened (small : SmallIfMixed p O (T + overhead) (s + N) (h + s) (s + j) (unseen p s) τ ε)
    (sizes : 9 ≤ j ∧ j + 65 ≤ h ∧ 2 * (h + s) + j + 10 ≤ N ∧ s + N ≤ 2 ^ 14) : O.Unmatchable p T N h j q (τ + 1 / 2 ^ 60) ε := by
  refine ⟨add_nonneg small.1 (by positivity), small.2.1, fun I _ A₀ f o o' _ ρ hI few d ho₀ ho₀' ne _ _ bound => ?_⟩
  obtain ⟨A, sub, card, ho, ho'⟩ := exists_marked few (by omega) ho₀ ho₀'
  have lifted := small.2.2 (Fin s ⊕ I) (Finset.univ.disjSum A) (lift ⊥ o f) (.inr o) (.inr o') ρ (by simp [hI]) (by simp [card])
    ((d.mono le_rfl sub).lift (by omega) (by simp; omega) ⊥ o) (by simpa) (by simpa) (by simpa)
    (by simpa only [Fintype.card_fin] using!
      mixes_of_shortened (J := Fin s) (H := h + s) (A := A) (by omega) (by simp; omega) (by omega) (gap f o o')) fun _ => bound _
  have near := (close_shortened (p := p) (J := Fin s) (I := I) (H := h + s) (h := h) (by simp) (by simp; omega)
    (by omega)).abs_ex_sub_le_mul (fun U => (abs_le.1 (bound U)).1) fun U => (abs_le.1 (bound U)).2
  replace lifted : |((randomCode p (Fin s ⊕ I) (h + s)).map shortened).ex (gap f o o')| ≤ τ * ρ + ε := lifted
  have slight := mul_le_mul_of_nonneg_left tiny_small ((abs_nonneg _).trans (bound ⊥))
  have ρ0 := (abs_nonneg _).trans (bound ⊥)
  rw [abs_le] at near lifted ⊢
  constructor <;> linarith only [near.1, near.2, lifted.1, lifted.2, slight, ρ0]

end EKEX.Masks
