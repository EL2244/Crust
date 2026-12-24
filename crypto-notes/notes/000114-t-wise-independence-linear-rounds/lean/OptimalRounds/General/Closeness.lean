import OptimalRounds.Definitions
import Shared.Algebra.Groups.PermCounting
import Shared.Probability.Uniform

/-!
# The ideal probability

A uniform permutation of `N` points sends `t` distinct inputs to `t` given distinct outputs with probability
`p₀ = 1 / (N (N - 1) ⋯ (N - t + 1))`. This file restates the notions of closeness in terms of `p₀`.
-/

noncomputable section
namespace OptimalRounds
open Equiv Finset Function AESIndependence

variable {V : Type} [Fintype V] {t : ℕ} {E : Law (V → V)} {ε ε' : ℝ} {x y : Fin t → V}

/-- The probability of one tuple among all tuples of `t` distinct points. -/
def p₀ (V : Type) [Fintype V] (t : ℕ) : ℝ := 1 / (Fintype.card V).descFactorial t

theorem p₀_nonneg : 0 ≤ p₀ V t := by unfold p₀; positivity

theorem le_card_of_injective (hx : Injective x) : t ≤ Fintype.card V := by
  simpa using Fintype.card_le_of_injective x hx

theorem descFactorial_pos (ht : t ≤ Fintype.card V) : (0 : ℝ) < (Fintype.card V).descFactorial t :=
  Nat.cast_pos.2 (Nat.descFactorial_pos.2 ht)

theorem p₀_pos (ht : t ≤ Fintype.card V) : 0 < p₀ V t := one_div_pos.2 (descFactorial_pos ht)

/-- `p₀ ≥ N⁻ᵗ`. -/
theorem inv_pow_le_p₀ (ht : t ≤ Fintype.card V) : 1 / (Fintype.card V : ℝ) ^ t ≤ p₀ V t :=
  one_div_le_one_div_of_le (descFactorial_pos ht) (by exact_mod_cast Nat.descFactorial_le_pow _ _)

theorem card_injective [DecidablePred fun x : Fin t → V => Injective x] :
    #{x : Fin t → V | Injective x} = (Fintype.card V).descFactorial t := by
  classical
  rw [← Fintype.card_subtype, Fintype.card_congr (subtypeInjectiveEquivEmbedding _ _), Fintype.card_embedding_eq,
    Fintype.card_fin]

theorem card_injective_mul_p₀ [DecidablePred fun x : Fin t → V => Injective x] (ht : t ≤ Fintype.card V) :
    #{x : Fin t → V | Injective x} * p₀ V t = 1 := by
  rw [card_injective, p₀, mul_one_div_cancel (descFactorial_pos ht).ne']

theorem sends_uniform (hx : Injective x) (hy : Injective y) : sends (uniformPermutation V) x y = p₀ V t := by
  classical
  have ht := le_card_of_injective hx
  have := descFactorial_pos ht
  have := Nat.factorial_pos (Fintype.card V - t)
  rw [sends, uniformPermutation, pr_law, pr_unif, Perm.card_filter_forall_apply_eq hx hy, Fintype.card_perm,
    Fintype.card_fin, ← Nat.factorial_mul_descFactorial ht, p₀, Nat.cast_mul]
  field_simp

theorem pointwiseClose_iff : PointwiseClose E t ε ↔
    ∀ x y : Fin t → V, Injective x → Injective y → |sends E x y - p₀ V t| ≤ ε * p₀ V t :=
  forall₄_congr fun _ _ hx hy => by rw [sends_uniform hx hy]

theorem separationAtMost_iff : SeparationAtMost E t ε ↔
    ∀ x y : Fin t → V, Injective x → Injective y → (1 - ε) * p₀ V t ≤ sends E x y :=
  forall₄_congr fun _ _ hx hy => by rw [sends_uniform hx hy]

theorem separation_of_pointwise (h : PointwiseClose E t ε) : SeparationAtMost E t ε := fun x y hx hy => by
  linarith [(abs_le.1 (h x y hx hy)).1]

theorem SeparationAtMost.mono (h : SeparationAtMost E t ε) (le : ε ≤ ε') : SeparationAtMost E t ε' :=
  fun x y hx hy => (mul_le_mul_of_nonneg_right (by linarith) (Law.pr_nonneg _ _)).trans (h x y hx hy)

omit [Fintype V] in
theorem sends_eq_mass (E : Law (V → V)) (x y : Fin t → V) : sends E x y = (E.map (· ∘ x)).mass y := by
  rw [Law.mass_map]
  exact E.pr_congr fun _ => funext_iff.symm

theorem sum_sends (E : Law (V → V)) (x : Fin t → V) : ∑ y, sends E x y = 1 := by
  simp only [sends_eq_mass, Law.sum_mass]

/-! ## Random permutations -/

omit [Fintype V] in
/-- The random function `E` is always a permutation. -/
def IsRandomPerm (E : Law (V → V)) : Prop := ∀ e ∈ E.support, Bijective e

omit [Fintype V] in
theorem isRandomPerm_law {K : Type} [Finite K] [Nonempty K] {e : K → V → V} (h : ∀ k, Bijective (e k)) :
    IsRandomPerm (law e) := fun _ mem => by
  obtain ⟨k, rfl⟩ := mem_support_law.1 mem
  exact h k

theorem isRandomPerm_withRandomKeys [AddCommGroup V] (π : ℕ → Perm V) (r : ℕ) : IsRandomPerm (withRandomKeys π r) :=
  isRandomPerm_law fun _ => Equiv.bijective _

omit [Fintype V] in
/-- A permutation keeps distinct points distinct, and equal points equal. -/
theorem IsRandomPerm.sends_eq_zero (hE : IsRandomPerm E) (h : ¬(Injective x ↔ Injective y)) : sends E x y = 0 :=
  Law.pr_eq_zero_iff.2 fun e he maps => h <| by
    rw [← funext maps]
    exact ((hE e he).injective.of_comp_iff x).symm

/-- The transition matrix of a random permutation is doubly stochastic. -/
theorem IsRandomPerm.sum_sends_left (hE : IsRandomPerm E) (y : Fin t → V) : ∑ x, sends E x y = 1 := by
  classical
  simp only [sends, Law.pr_eq]
  rw [← Law.ex_sum, ← E.ex_one]
  refine E.ex_congr_support fun e he => ?_
  have unique (x : Fin t → V) : (∀ i, e (x i) = y i) ↔ x = (Equiv.ofBijective e (hE e he)).symm ∘ y := by
    simp [funext_iff, Equiv.eq_symm_apply]
  simp [unique]

/-! ## Exceptional fractions -/

variable {Ω : Type} [Finite Ω] [Nonempty Ω] {A B : Ω → Prop}

theorem ForAllBut.mono (h : ForAllBut ε A) (le : ε ≤ ε') (imp : ∀ ω, A ω → B ω) : ForAllBut ε' B :=
  (Law.pr_mono _ fun ω => mt (imp ω)).trans (le_trans h le)

theorem ForAllBut.and (hA : ForAllBut ε A) (hB : ForAllBut ε' B) : ForAllBut (ε + ε') fun ω => A ω ∧ B ω :=
  (Law.pr_le_add _ fun _ => not_and_or.1).trans (add_le_add hA hB)

theorem forAllBut_of_one_le (h : 1 ≤ ε) : ForAllBut ε A := (Law.pr_le_one _ _).trans h

end OptimalRounds
