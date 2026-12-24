import Mathlib
open Finset
namespace LeafProofGame

/-- Triangular masking: if coordinate i of g determines r i once the earlier coordinates of r agree,
g is injective. -/
theorem triangular_inj {k : ℕ} {R M : Fin k → Type*} (g : (∀ i, R i) → ∀ i, M i)
    (h : ∀ i r r', (∀ j < i, r j = r' j) → g r i = g r' i → r i = r' i) :
    Function.Injective g := by
  intro r r' e
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih => exact h i r r' ih (congrFun e i)

theorem triangular_bij {k : ℕ} {R M : Fin k → Type*} [∀ i, Fintype (R i)] [∀ i, Fintype (M i)]
    (hc : ∀ i, Fintype.card (R i) = Fintype.card (M i)) (g : (∀ i, R i) → ∀ i, M i)
    (h : ∀ i r r', (∀ j < i, r j = r' j) → g r i = g r' i → r i = r' i) :
    Function.Bijective g := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨triangular_inj g h, by simp [Fintype.card_pi, hc]⟩

open Classical in
/-- Two-step masking with surplus randomness: if the first output has constant fibre size n1 and,
for each first randomness, the second output has constant fibre size n2 in the second randomness,
then the pair has constant fibre size n1*n2 (is uniform). Iterate for more steps. -/
theorem uniform_step {R1 R2 M1 M2 : Type*} [Fintype R1] [Fintype R2] (g1 : R1 → M1)
    (g2 : R1 → R2 → M2) (n1 n2 : ℕ) (h1 : ∀ m, #{r | g1 r = m} = n1)
    (h2 : ∀ r1 m, #{r | g2 r1 r = m} = n2) (m1 : M1) (m2 : M2) :
    #{p : R1 × R2 | g1 p.1 = m1 ∧ g2 p.1 p.2 = m2} = n1 * n2 := by
  rw [card_filter, Fintype.sum_prod_type, ← h1 m1, card_filter, sum_mul]
  refine sum_congr rfl fun r1 _ => ?_
  by_cases h : g1 r1 = m1
  · simp only [h, true_and, if_true, one_mul]
    rw [← h2 r1 m2, card_filter]
  · simp [h]

open Classical in
/-- A surjective additive map plus any offset is uniform: every fibre has the size of the kernel. -/
theorem affine_uniform {R M : Type*} [AddCommGroup R] [AddCommGroup M] [Fintype R]
    (φ : R →+ M) (hφ : Function.Surjective φ) (c m : M) :
    #{r | c + φ r = m} = #{r | φ r = 0} := by
  obtain ⟨r0, hr0⟩ := hφ (m - c)
  apply card_bij (fun r _ => r - r0)
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    rw [map_sub, hr0, ← hr]; abel
  · intro a _ b _ e; exact sub_left_injective e
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    exact ⟨b + r0, by simp [hb, hr0], by simp⟩

variable {F : Type*} [Field F]

/-- λ-trick for the masked product. -/
theorem lam_product (a b α β π1 π2 m1 m2 l : F) (h1 : m1 = a * β + b * α + π1)
    (h2 : m2 = α * β + π2) :
    (a + l * α) * (b + l * β) = a * b + l * (m1 - π1) + l ^ 2 * (m2 - π2) := by
  subst h1 h2; ring

/-- Mask-folding identity. -/
theorem lam_inner {ι : Type*} [Fintype ι] (f G A B : ι → F) (l : F) :
    ∑ i, (f i + l * G i) * (l * A i + B i)
      = ∑ i, f i * B i + l * (∑ i, f i * A i + ∑ i, G i * B i) + l ^ 2 * ∑ i, G i * A i := by
  simp only [mul_add, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

open Polynomial in
/-- A nonzero quadratic error vanishes at at most 2 challenges. -/
theorem quad_roots (d0 d1 d2 : F) (h : ¬ (d0 = 0 ∧ d1 = 0 ∧ d2 = 0)) (Z : Finset F)
    (hZ : ∀ z ∈ Z, d0 + d1 * z + d2 * z ^ 2 = 0) : #Z ≤ 2 := by
  let p : F[X] := C d2 * X ^ 2 + C d1 * X + C d0
  have hp : p ≠ 0 := by
    intro h0
    have c0 := congrArg (fun q => coeff q 0) h0
    have c1 := congrArg (fun q => coeff q 1) h0
    have c2 := congrArg (fun q => coeff q 2) h0
    simp [p, coeff_X, coeff_C] at c0 c1 c2
    exact h ⟨c0, c1, c2⟩
  refine le_trans (card_le_degree_of_subset_roots (p := p) ?_) natDegree_quadratic_le
  intro z hz
  rw [mem_roots hp, IsRoot]
  have := hZ z hz
  simp only [p, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  linear_combination this

variable [CharP F 2]

/-- eq-round: h = h0 + h1 X + h2 X², claim = (1-r) h(0) + r h(1). -/
theorem eq_round (h0 h1 h2 r x claim : F) (hc : claim = (1 - r) * h0 + r * (h0 + h1 + h2)) :
    h0 + h1 * x + h2 * x ^ 2 = claim + (r + x) * h1 + (r + x ^ 2) * h2 := by
  have h : (2 : F) = 0 := CharP.cast_eq_zero F 2
  subst hc
  linear_combination (-(r * h1) - r * h2) * h

/-- plain round: claim = h(0) + h(1). -/
theorem plain_round (h0 h1 h2 x claim : F) (hc : claim = h0 + (h0 + h1 + h2)) :
    h0 + h1 * x + h2 * x ^ 2 = h0 + x * (claim + h2) + x ^ 2 * h2 := by
  have h : (2 : F) = 0 := CharP.cast_eq_zero F 2
  subst hc
  linear_combination (-(x * h0) - x * h2) * h

/-- Soundness of an eq-round: a nonzero claim error e stays nonzero except for ≤ 2 challenges,
whatever the errors e1, e2 in the two sent coefficients. -/
theorem eq_round_sound (e e1 e2 r : F) (he : e ≠ 0) (Z : Finset F)
    (hZ : ∀ x ∈ Z, e + (r + x) * e1 + (r + x ^ 2) * e2 = 0) : #Z ≤ 2 := by
  apply quad_roots (e + r * e1 + r * e2) e1 e2
  · rintro ⟨a, b, c⟩; rw [b, c] at a; exact he (by simpa using a)
  · intro z hz; linear_combination hZ z hz

/-- Soundness of a plain round. -/
theorem plain_round_sound (e e0 e2 : F) (he : e ≠ 0) (Z : Finset F)
    (hZ : ∀ x ∈ Z, e0 + x * (e + e2) + x ^ 2 * e2 = 0) : #Z ≤ 2 := by
  apply quad_roots e0 (e + e2) e2
  · rintro ⟨_, b, c⟩; rw [c] at b; exact he (by simpa using b)
  · intro z hz; linear_combination hZ z hz

#print axioms triangular_bij
#print axioms uniform_step
#print axioms affine_uniform
#print axioms lam_inner
#print axioms eq_round
#print axioms plain_round
#print axioms eq_round_sound
#print axioms plain_round_sound
end LeafProofGame
