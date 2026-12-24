import Toolkit.StandardForms.NormalForm.ErrorAsSecret
import Toolkit.StandardForms.ManySecrets.Columns
import Toolkit.StandardForms.SyndromeForm.BothDirections
/-!
# Section 4: standard forms

Almost every scheme uses a short secret, several secrets with one matrix, or a parity-check matrix. This section gives
the three reductions with exact bounds.
-/
namespace Toolkit
noncomputable section
open Classical Cryptography Law Matrix
open Fintype (card_fin)
variable {B : Operations} {ρ n m r ℓ c c' : ℕ}

/-!
## A secret drawn like the error

If `n` samples `(A₁, b₁)` have an invertible matrix, then their error `e₁` determines the secret. So the reduction can
eliminate the secret from the other samples `(A₂, b₂)`, and `e₁` takes its place.
-/

section
variable {R : Type} [CommRing R] [Finite R] [Arith B R] (res : LocalWithResidue R ρ) (inv : Inverts B R c) (pos : 1 ≤ n)
include res inv pos

/-- Gaussian elimination chooses `n` of the first `n + g` rows, without looking at the labels. They form an invertible
matrix with probability `π_ρ(n, g)`. -/
theorem NormalForm.choose_invertible_rows (g : ℕ) :
    ∃ pick : Matrix (Fin (n + g)) (Fin n) R → Fin n → Fin (n + g),
      Computes B pick (gaussCost (n + g) n c) ∧ (unif _).pr (PicksWell pick) = spanProbability ρ n g := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨pick, finds, program⟩ := pivots_program (k := Fin (n + g)) (n := Fin n) inv res
  have chance := pr_hasPivots (m := Fin (n + g)) (n := Fin n) (k := g) res (by simp)
  have same : PicksWell pick = HasPivots := funext fun A => propext ⟨fun h => ⟨_, h⟩, finds A⟩
  simp only [card_fin] at program chance
  exact ⟨pick, program, same ▸ chance⟩

/-- Theorem 4.1, before the steps are rounded up. -/
theorem NormalForm.reduces (g m : ℕ) (ψ : Law R) :
    ReducesBoth B (Plain R n (n + g + m) (ψ.iid _)) ⟨unif _, ψ.iid (Fin n), ψ.iid (Fin m)⟩
      (steps n g m c) fun ε => ε / spanProbability ρ n g := by
  have : NeZero n := ⟨by omega⟩
  have := res.nontrivial
  have likely : 0 < spanProbability ρ n g := fullRank_pos res.one_lt _ _
  have inverts := invert_program (n := Fin n) inv res
  obtain ⟨pick, picks, chance⟩ := choose_invertible_rows res inv pos g
  -- Divide the samples into the first `n + g` and the last `m`.
  have divide := ReducesBoth.fewer_samples (B := B) (m := Fin (n + g + m)) (m' := Fin (n + g) ⊕ Fin m)
    (unif (Fin n → R)) (by simp) ψ
  -- Select `n` of the first, and use them to eliminate the secret from the last.
  have eliminate : ReducesBoth B ⟨unif _, unif (Fin n → R), ψ.iid (Fin (n + g) ⊕ Fin m)⟩
      ⟨unif _, ψ.iid (Fin n), ψ.iid (Fin m)⟩ _ fun ε => ε / spanProbability ρ n g :=
    { decision := .one ((test_calls inverts).on (select_program picks)) fun D ε small => by
        rw [le_div_iff₀' likely, ← chance]
        exact (systematic_iid (n := Fin n) (m := Fin m) ψ ▸ test_adv pick (chosen_errors pick ψ) D).ge.trans small
      search := .one ((solve_calls inverts).on (select_program picks)) fun D ε small => by
        rw [le_div_iff₀' likely, ← chance]
        exact (solve_adv pick ψ D).trans small }
  exact (divide.then eliminate).cost (by unfold steps; cost)

/-- The steps of the reduction to the systematic form: one elimination and one product. -/
def SystematicForm.steps (n m c : ℕ) : ℕ := 2 * (n + m) + gaussCost n n c + 2 * (m + 2) * (n + 2) ^ 2

open NormalForm (systematic test_calls test_adv select) in
/-- Remark 4.2, before the steps are rounded up. The reduction takes the first `n` rows as they come. They are invertible
with probability at least `2 / 7`. -/
theorem SystematicForm.reduces (χ : Law (Fin (n + m) → R)) :
    Reduces B (Plain R n (n + m) χ).adv (vsUniform (systematicSyndrome R n m χ)).adv 1 1 (steps n m c)
      fun ε => 7 / 2 * ε := by
  have : NeZero n := ⟨by omega⟩
  have divide := ReducesBoth.select_uniform (B := B) (unif (Fin n → R)) χ finSumFinEquiv.injective
  have target : vsUniform (systematicSyndrome R n m χ) = systematic (χ.map (· ∘ finSumFinEquiv)) := rfl
  rw [target]
  generalize χ.map (· ∘ finSumFinEquiv) = χ' at divide ⊢
  have eliminate : Reduces B (plain R _ (Fin n) χ').adv (systematic χ').adv 1 1 _
      fun ε => ε / invertibleFraction R (Fin n) := .one (test_calls (invert_program inv res)) fun D ε small => by
    have scaled := test_adv (fun _ : Matrix (Fin n) (Fin n) R => id) (χ := χ') (χ' := χ') (by simp) D
    simp only [select, Sum.map_id_id, submatrix_id_id, Function.comp_id] at scaled
    exact (le_div_iff₀' invertibleFraction_pos).2 (scaled.ge.trans small)
  exact (divide.decision.then eliminate).round one_pos (Decision.adv_nonneg _) (by unfold steps; cost)
    (div_le_mul (by norm_num) (le_trans (by norm_num) (two_sevenths_le_invertibleFraction res)))

end

/-- **Theorem 4.1.** -/
theorem normal_form : NormalForm := fun _ _ _ _ _ _ _ g m _ ψ res pos inv =>
  (NormalForm.reduces res inv pos g m ψ).cost (by unfold NormalForm.steps gaussCost; ring_nf; omega)

theorem normal_form_sized : NormalForm.Sized := fun B _ =>
  have res : LocalWithResidue (ZMod (2 ^ 15)) 2 := residue_zmod Nat.prime_two 14 rfl
  (normal_form B _ 2 640 10 648 _ _ res (by omega) inverse_table).round (by simp only [Nat.card_zmod]; decide)
    (div_le_mul (by norm_num) (le_trans (by norm_num) (le_fullRank res.two_le _ _)))

/-- **Remark 4.2.** -/
theorem systematic_form : SystematicForm := fun _ _ _ _ _ _ _ _ _ χ res pos inv =>
  (SystematicForm.reduces res inv pos χ).cost (by unfold SystematicForm.steps gaussCost; ring_nf; omega)

/-!
## Many secrets with one matrix

Given `A`, anyone can draw a fresh column of labels. So a hybrid argument (`many_columns`) replaces the columns one at a
time. For the converse, keep one column.
-/

open ManySecrets in
/-- **Theorem 4.3.** -/
theorem many_secrets : ManySecrets := by
  intro B R _ _ _ n m ℓ c c' σ χ pos secret error
  obtain ⟨ℓ, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  simp only [NoisyEquations.adv, one_secret_eq, many_secrets_eq]
  constructor
  · have hybrids := many_columns (n := Fin (ℓ + 1)) (𝒜 := unif _) (e := (ℓ + 1) * (2 * (m + 1) * (n + 3) + c + c')) _
      (labels_program secret error) (by cost) (by cost)
    rwa [card_fin] at hybrids
  · have random := keepColumn_joint (R := R) (n := n) (m := m) (0 : Fin (ℓ + 1)) fun _ => unif _
    rw [columns_uniform] at random
    exact .of_maps (keepColumn_program 0) (keepColumn_joint 0 _) random

theorem many_secrets_sized : ManySecrets.Sized := fun B _ bit =>
  have secret : Draws B (unif (Fin 2048 → ZMod 2)) _ := Program.uniform.uniformArray
  have error : Draws B ((lpnError (ZMod 2) (1 / 16)).iid (Fin 4096)) _ := Program.pi fun _ => bit
  (many_secrets B _ 2048 4096 256 _ _ _ _ (by omega) secret error).1.le le_rfl
    (by simp only [card_fin]; decide) fun _ => by norm_num

/-!
## The parity-check form

Complete `A` by uniform columns to an invertible matrix, with one try and up to 22 retries. The last `r` rows `H` of the
inverse satisfy `H A = 0`, so `H b` is the syndrome of the error. The factor `1.001` allows for a failure to complete `A`.
The additive term is there because `H` always has full rank, and a uniform matrix may not.
-/

namespace SyndromeForm
variable {R : Type} [CommRing R] [Finite R] [Arith B R] (res : LocalWithResidue R ρ) (inv : Inverts B R c)
  (size : m = n + r) (χ : Law (Fin m → R))
include res inv size

/-- From the plain problem to the parity-check form, with the bound of equation (4.2), which holds for any `n`. -/
theorem to_syndrome (large : 11 ≤ r) :
    ReducesBoth B (Plain R n m χ) (Syn R r m χ) (steps m c) fun ε => 1.001 * ε + (ρ : ℝ)⁻¹ ^ n / (ρ - 1) := by
  have : NeZero m := ⟨by omega⟩
  refine (forward (size ▸ finSumFinEquiv) 22 χ (invert_program inv res)).round (by simp [steps]) fun ε nonneg => ?_
  simpa only [card_fin] using bound_le (m := Fin m) (n := Fin n) (r := Fin r) res (by simp [size]) (by simpa) nonneg

/-- Conversely, complete `H`, take `A` from the inverse, and draw labels that are uniform among those with the given
syndrome. -/
theorem of_syndrome (large : 11 ≤ n) :
    ReducesBoth B (Syn R r m χ) (Plain R n m χ) (steps m c) fun ε => 1.001 * ε + (ρ : ℝ)⁻¹ ^ r / (ρ - 1) := by
  have : NeZero m := ⟨by omega⟩
  rw [add_comm] at size
  refine (backward (size ▸ finSumFinEquiv) 22 χ (invert_program inv res)).round (by simp [steps]) fun ε nonneg => ?_
  simpa only [card_fin] using bound_le (m := Fin m) (n := Fin r) (r := Fin n) res (by simp [size]) (by simpa) nonneg

end SyndromeForm

/-- **Theorem 4.4.** -/
theorem syndrome_form : SyndromeForm := by
  intro B R _ _ _ ρ n r m c χ res manyUnknowns manyChecks size inv
  have steps : SyndromeForm.steps m c ≤ 400 * (m + 1) ^ 2 * (m + c + 5) := by
    unfold SyndromeForm.steps gaussCost; ring_nf; omega
  have bound (k : ℕ) (ε : ℝ) (_ : 0 ≤ ε) := add_le_add (le_refl (1.001 * ε)) (rankDeficit_le res k)
  exact ⟨(SyndromeForm.to_syndrome res inv size χ manyChecks).round steps (bound n),
    (SyndromeForm.of_syndrome res inv size χ manyUnknowns).round steps (bound r)⟩

theorem syndrome_form_sized : SyndromeForm.Sized := fun B _ =>
  (syndrome_form B _ 2 640 640 1280 _ _ (residue_zmod Nat.prime_two 0 rfl) (by omega) (by omega) rfl inverse_table).1.round
    (by simp only [Nat.card_zmod]; decide) fun _ _ => by rw [Nat.cast_ofNat]

end
end Toolkit
