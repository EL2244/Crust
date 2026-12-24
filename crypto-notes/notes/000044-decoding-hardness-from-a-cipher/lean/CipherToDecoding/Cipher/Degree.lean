import CipherToDecoding.Cipher.Polynomials
import Shared.Probability.Part

/-!
# A middle bit has low degree from both ends

A round doubles the degree in either direction. If the rounds are split as `R₁ + R₂`, a bit of the middle state has
degree at most `d_P = 2 ^ R₁` in the plaintext, and at most `d_C = 2 ^ R₂` in the input `u` of the last step.
-/

noncomputable section
namespace CipherToDecoding
open Complexity Finset Matrix

section Rounds
variable {X : Type} [Bits X] {n d : ℕ} {v : X → Block n}

theorem degLE_chi (h : ∀ i, DegLE (v · i) d) (i : ZMod n) : DegLE (fun x => chi (v x) i) (d * 2) :=
  ((h i).mono (by omega)).add ((((h _).add (.const 1)).mul (h _)).mono (by omega))

theorem degLE_sboxes (h : ∀ i, DegLE (v · i) d) (i : ZMod n) : DegLE (fun x => sboxes (v x) i) (d * 2) :=
  degLE_chi (v := fun x (j : ZMod 3) => v x (3 * (i.val / 3) + j.val : ℕ)) (fun _ => h _) _

theorem degLE_dotProduct [NeZero n] (h : ∀ i, DegLE (v · i) d) (a : Block n) : DegLE (fun x => a ⬝ᵥ v x) d :=
  DegLE.sum univ fun j _ => ((DegLE.const (d := 0) (a j)).mul (h j)).mono (by omega)

end Rounds

namespace Cipher
variable (E : Cipher) (ω : E.Instance) {R₁ R₂ : ℕ}

/-- From the plaintext, the state after `R₁` rounds has degree at most `2 ^ R₁`. -/
theorem degLE_state (h : R₁ ≤ E.rounds) (i : ZMod E.n) : DegLE (fun P => E.state ω P R₁ i) (2 ^ R₁) := by
  induction R₁ generalizing i with
  | zero => exact (DegLE.apply i).add (.const _)
  | succ r ih =>
    exact ((degLE_dotProduct (degLE_sboxes (ih (by omega))) _).add (.const _)).congr fun P =>
      congrFun (E.state_succ ω P ⟨r, h⟩) i

/-- From the input `u` of the last step, the state `R₂` rounds earlier has degree at most `2 ^ R₂`. -/
theorem exists_degLE_backwards (h : R₁ + R₂ = E.rounds) :
    ∃ g : Block E.n → Block E.n, (∀ i, DegLE (g · i) (2 ^ R₂)) ∧ ∀ P, E.state ω P R₁ = g (E.state ω P E.rounds) := by
  induction R₂ generalizing R₁ with
  | zero => exact ⟨id, DegLE.apply, fun P => congrArg _ h⟩
  | succ r ih =>
    obtain ⟨g, deg, hg⟩ := ih (R₁ := R₁ + 1) (by omega)
    let round : Fin E.rounds := ⟨R₁, by omega⟩
    exact ⟨fun u => sboxes ((ω.2 round)⁻¹.val *ᵥ (g u + E.roundKey round.succ ω.1)),
      degLE_sboxes fun _ => degLE_dotProduct (fun i => (deg i).add (.const _)) _,
      fun P => (E.state_eq_of_succ ω P round).trans (by rw [hg])⟩

/-- **The middle bit,** computed from both ends. We take a bit of the middle state on which the plaintexts `0` and `e₀`
differ, so that the coefficient of the monomial `P₀` is 1 under every instance. It is balanced, since the rounds are a
permutation. -/
theorem exists_middle_bit (h : R₁ + R₂ = E.rounds) :
    ∃ (ψ : Monomial E.n (2 ^ R₁) → F2) (g : Block E.n → F2), mon _ (Pi.single 0 1) ⬝ᵥ ψ = 1 ∧ DegLE g (2 ^ R₂) ∧
      (∀ P, mon _ P ⬝ᵥ ψ = g (E.state ω P E.rounds)) ∧ ((unif (Block E.n)).pr fun P => mon _ P ⬝ᵥ ψ = 1) = 1 / 2 := by
  obtain ⟨i, ψ, unit, hψ⟩ := exists_bit_eq_mon (E.state_bijective ω R₁).1 (E.degLE_state ω (R₁ := R₁) (by omega))
  obtain ⟨g, deg, hg⟩ := E.exists_degLE_backwards ω h
  refine ⟨ψ, fun u => g u i + E.state ω 0 R₁ i, unit, (deg i).add (.const _), fun P => by rw [hψ, hg P], ?_⟩
  simp only [hψ]
  rw [pr_unif_comp (law_bijective (E.state_bijective ω R₁)) fun v => v i + E.state ω 0 R₁ i = 1,
    pr_unif_comp (law_apply (K := fun _ => F2) i) fun b => b + E.state ω 0 R₁ i = 1,
    pr_unif_comp (law_add_right _) (· = (1 : F2)), pr_unif_eq, ZMod.card, Nat.cast_ofNat]

end Cipher

/-- Up to a factor 2, the rounds can be split to meet any two bounds on the degrees with a product of `2 ^ R`. -/
theorem exists_split (R : ℕ) {x z : ℝ} (hx : 1 ≤ x) (hz : 1 ≤ z) (h : 2 ^ R ≤ x * z) :
    ∃ R₁ R₂, R₁ + R₂ = R ∧ 2 ^ R₁ ≤ x ∧ 2 ^ R₂ ≤ 2 * z := by
  induction R generalizing x with
  | zero => exact ⟨0, 0, rfl, by simpa, by rw [pow_zero]; linarith⟩
  | succ R ih =>
    rcases le_total x 2 with small | large
    · exact ⟨0, R + 1, zero_add _, by simpa, h.trans (mul_le_mul_of_nonneg_right small (by linarith))⟩
    · obtain ⟨R₁, R₂, split, h₁, h₂⟩ := ih (x := x / 2) (by linarith) (by rw [pow_succ] at h; linarith)
      exact ⟨R₁ + 1, R₂, by omega, by rw [pow_succ]; linarith, h₂⟩

end CipherToDecoding
