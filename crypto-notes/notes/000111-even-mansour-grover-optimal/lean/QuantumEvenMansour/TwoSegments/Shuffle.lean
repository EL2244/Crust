import QuantumEvenMansour.Majority.Ties
import QuantumEvenMansour.TwoSegments.Involutions

/-! # One segment carries out a shuffle

Two layers of votes permute the last points of the paths in any way we like. The paper averages over the ways to choose
the two layers. Here one fixed choice is enough, since the paths already carry uniform labels. -/

noncomputable section
namespace QuantumEvenMansour.Majority
open Equiv Finset
open Fintype (card)
open scoped BigOperators
variable {X : Type} [Fintype X] [DecidableEq X] {ℓ s : ℕ} {R : Finset (Fin ℓ)}

/-- The votes that carry out the shuffle `ρ`. -/
def shuffle (R : Finset (Fin ℓ)) (ρ : Perm X) : Operator (Layers ℓ X) :=
  majorities R (factorization ρ).second * majorities R (factorization ρ).first

theorem expect_shuffle_sq (odd : #R % 2 = 1) (ρ : Perm X) (f : Layers ℓ X → ℝ) :
    𝔼 H : Layers ℓ X, shuffle R ρ f H ^ 2 = 𝔼 H : Layers ℓ X, f H ^ 2 := by
  rw [shuffle, Module.End.mul_apply, expect_majorities_sq odd, expect_majorities_sq odd]

theorem shuffle_const (odd : #R % 2 = 1) (ρ : Perm X) (a : ℝ) : shuffle R ρ (fun _ => a) = fun _ => a := by
  rw [shuffle, Module.End.mul_apply, majorities_const odd (factorization ρ).disjoint_first,
    majorities_const odd (factorization ρ).disjoint_second]

/-- The votes make the shuffle come true. -/
theorem shuffle_mul_ends (ρ : Perm X) (u : Perm X → Perm X → ℝ) (f : Layers ℓ X → ℝ) :
    shuffle R ρ (fun H => u (H 0) (H (Fin.last ℓ) * ρ) * f H) = fun H => u (H 0) (H (Fin.last ℓ)) * shuffle R ρ f H := by
  have first := majorities_mul_ends (R := R) (factorization ρ).disjoint_first
    (fun σ τ => u σ (τ * exchange (factorization ρ).second)) f
  simp only [mul_assoc, (factorization ρ).product] at first
  simp only [shuffle, Module.End.mul_apply]
  rw [first, majorities_mul_ends (factorization ρ).disjoint_second]

/-- A uniform shuffle is a one-time pad. After it, conditioning on the permutation that the segment computes does not
change the length of a function. -/
theorem expect_shuffle_sq_given (odd : #R % 2 = 1) (T : Perm X) (f : Layers ℓ X → ℝ) :
    𝔼 ρ : Perm X, 𝔼 H : Layers ℓ X, (if endToEnd H = T then (card (Perm X) : ℝ) else 0) * shuffle R ρ f H ^ 2 =
      𝔼 H : Layers ℓ X, f H ^ 2 := by
  have undo (ρ : Perm X) :
      𝔼 H : Layers ℓ X, (if endToEnd H = T then (card (Perm X) : ℝ) else 0) * shuffle R ρ f H ^ 2 =
        𝔼 H : Layers ℓ X, (if H (Fin.last ℓ) * ρ * (H 0)⁻¹ = T then (card (Perm X) : ℝ) else 0) * f H ^ 2 := by
    have root (σ : Perm X) : √(if σ = T then (card (Perm X) : ℝ) else 0) ^ 2 = if σ = T then (card (Perm X) : ℝ) else 0 :=
      Real.sq_sqrt (by split_ifs <;> positivity)
    have := expect_shuffle_sq odd ρ fun H => √(if H (Fin.last ℓ) * ρ * (H 0)⁻¹ = T then (card (Perm X) : ℝ) else 0) * f H
    rw [shuffle_mul_ends ρ fun σ τ => √(if τ * σ⁻¹ = T then (card (Perm X) : ℝ) else 0)] at this
    simp only [mul_pow, root] at this
    exact this
  simp only [undo]
  rw [expect_comm]
  refine expect_congr rfl fun H _ => ?_
  have solve (ρ : Perm X) : H (Fin.last ℓ) * ρ * (H 0)⁻¹ = T ↔ ρ = (H (Fin.last ℓ))⁻¹ * (T * H 0) := by
    rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
  simp only [solve, expect_boole_mul']

variable [AddCommGroup X] {Θ : Type} [Fintype Θ] {k : Θ → ℕ → X} {f : Θ → (Fin ℓ → Perm X) → ℝ}
  {x : Point (Fin ℓ) X} {φ : X → ℝ} {p : ℝ}

/-- The error of a layer of votes `μ'` that follows a layer `μ`. Each of its at most N / 2 pairs involves at most four
paths: its own two, and their partners in `μ`. -/
theorem expect_commutator_layer_sq_le (odd : #R = 2 * s + 1) (hφ : ∀ y, |φ y| ≤ 1) (hp : 0 ≤ p)
    (small : x.1 ∈ R → ∀ U : Finset X, #U ≤ 4 →
      ∑ A ∈ (R.erase x.1).powersetCard s, 𝔼 θ : Θ, influence (k θ) (f θ) x A U ≤ #U / card X * p)
    {μ μ' : Finset (X × X)} (h : DisjointPairs μ) (h' : DisjointPairs μ') {m : ℕ} (hm : m ≤ 4)
    (paths : ∀ e ∈ μ', ∃ U : Finset X, #U ≤ m ∧ members e ⊆ U ∧ ∀ e' ∈ μ, e'.1 ∈ U ↔ e'.2 ∈ U) :
    𝔼 θ : Θ, 𝔼 H : Layers ℓ X,
      commutatorWith (majorities R μ') (phase (k θ) x φ) (majorities R μ fun H => f θ (rounds (k θ) H)) H ^ 2 ≤
      2 * m * p := by
  simp only [expect_commutator_majorities_sq _ x φ (show #R % 2 = 1 by omega) h', expect_sum_comm]
  calc _ ≤ ∑ _e ∈ μ', 4 * (m / card X * p) := sum_le_sum fun e he => ?_
    _ = 2 * #μ' / card X * (2 * m * p) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity)
      (div_le_one_of_le₀ (by exact_mod_cast h'.two_mul_card_le) (by positivity))
  by_cases swapRound : x.1 ∈ R
  · obtain ⟨U, few, sub, closed⟩ := paths e he
    refine (expect_le_expect fun θ _ =>
      expect_commutator_majority_sq_le (k θ) x φ odd hφ h (h'.ne e he) closed sub (f θ)).trans ?_
    rw [← mul_expect, expect_sum_comm]
    exact mul_le_mul_of_nonneg_left ((small swapRound U (few.trans hm)).trans (by gcongr)) (by norm_num)
  · simp only [commutator_majority_of_notMem _ x φ swapRound, Pi.zero_apply, zero_pow two_ne_zero, expect_const_zero]
    positivity

/-- **Lemma 8.3** within one segment. The parameter `θ` stands for the key and the other segment. -/
theorem expect_commutator_shuffle_sq_le (odd : #R = 2 * s + 1) (hφ : ∀ y, |φ y| ≤ 1) (hp : 0 ≤ p)
    (small : x.1 ∈ R → ∀ U : Finset X, #U ≤ 4 →
      ∑ A ∈ (R.erase x.1).powersetCard s, 𝔼 θ : Θ, influence (k θ) (f θ) x A U ≤ #U / card X * p) (ρ : Perm X) :
    𝔼 θ : Θ, 𝔼 H : Layers ℓ X, commutatorWith (shuffle R ρ) (phase (k θ) x φ) (fun H => f θ (rounds (k θ) H)) H ^ 2 ≤
      24 * p := by
  rw [shuffle]
  obtain ⟨μ, μ', h, h', -⟩ := factorization ρ
  have first := expect_commutator_layer_sq_le odd hφ hp small (μ := ∅) ⟨by simp, by simp⟩ h (m := 2) (by omega)
    fun e _ => ⟨members e, card_le_two, subset_refl _, by simp⟩
  have second := expect_commutator_layer_sq_le odd hφ hp small h h' le_rfl fun e _ =>
    ⟨members e ∪ (members e).image (exchange μ).symm,
      (card_union_le _ _).trans (add_le_add (card_le_two (a := e.1) (b := e.2)) (card_image_le.trans card_le_two)),
      subset_union_left, fun e' he' => by
        simp only [mem_union, mem_image, Equiv.symm_apply_eq, exists_eq_right, exchange_fst h he', exchange_snd h he']
        exact or_comm⟩
  simp only [majorities_empty] at first
  simp only [commutatorWith_mul, Pi.add_apply]
  refine (expect_le_expect fun θ _ => expect_le_expect fun H _ => add_sq_le).trans ?_
  simp only [expect_add_distrib, ← mul_expect, expect_majorities_sq (show #R % 2 = 1 by omega)]
  push_cast at first second
  linarith

end QuantumEvenMansour.Majority
