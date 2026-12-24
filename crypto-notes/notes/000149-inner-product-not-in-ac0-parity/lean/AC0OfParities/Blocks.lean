import AC0OfParities.Mask
import AC0OfParities.RandomWalk
import Shared.Algebra.MvPolynomial.Cube

/-!
# A basis adapted to `J`

On one block of variables, whose weights add up to `D + 1`, the basis consists of `u₊ = 1`, `u₋ = ϖ j`, and
`ϖ ^ ω(S) (1 - z_S)` for the other sets `S`. Here `j` is the sign of the AND of the block. For a pair of bits and `D = 1`
these are the four functions in the table of Section 2.3. On many blocks we take products, so that the exponents add up to a
random walk.
-/

noncomputable section

namespace AC0OfParities

open Submodule Finset

variable {D : ℕ}

/-! ## One block -/

namespace Block

variable {B : Type} (ω : B → ℕ)

/-- The monomial `z_S`. -/
def monomial (S : Finset B) : (B → ZMod 2) → ℝ := fun z => ∏ i ∈ S, ((z i).val : ℝ)

theorem asBit_prod (S : Finset B) : asBit (fun z : B → ZMod 2 => ∏ i ∈ S, z i) = monomial S := by
  funext z
  simp only [asBit, monomial]
  induction S using Finset.cons_induction with
  | empty => simp
  | cons i S hi ih => rw [prod_cons, prod_cons, ← ih]; obtain h | h := bit_cases (z i) <;> simp [h]

variable (D) in
/-- The monomial with the factor that brings it into `Λ`. -/
def weighted (S : Finset B) : (B → ZMod 2) → ℝ := (ϖ D ^ ∑ i ∈ S, ω i) • monomial S

theorem weighted_empty : weighted D ω ∅ = 1 := funext fun z => by simp [weighted, monomial]

variable [DecidableEq B]

theorem monomial_mul (S T : Finset B) : monomial S * monomial T = monomial (S ∪ T) := by
  have indicator (S : Finset B) (z) : monomial S z = if ∀ i ∈ S, z i = 1 then 1 else 0 := by
    rw [← prod_boole]
    exact prod_congr rfl fun i _ => Complexity.F2.cast_val _
  funext z
  simp only [Pi.mul_apply, indicator, ite_zero_mul_ite_zero, mul_one, mem_union, or_imp, forall_and]

theorem weighted_mul (S T : Finset B) : weighted D ω S * weighted D ω T = (ϖ D ^ ∑ i ∈ S ∩ T, ω i) • weighted D ω (S ∪ T) := by
  rw [weighted, weighted, weighted, smul_mul_smul_comm, monomial_mul, smul_smul, ← pow_add, ← pow_add, ← sum_union_inter,
    add_comm]

variable [Fintype B]

/-- The monomials are independent, and there are as many of them as there are points. -/
theorem span_monomial : span ℝ (Set.range (monomial (B := B))) = ⊤ :=
  have cube : RangesOverCube fun (z : B → ZMod 2) i => ((z i).val : ℝ) :=
    ⟨fun z i => by simp [Complexity.F2.cast_val, -ZMod.natCast_val],
      fun x => ⟨ofBool ∘ x, funext fun i => by cases h : x i <;> simp [ofBool, cubePoint, h]⟩⟩
  cube.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)

variable (D) in
/-- The basis. A set of variables is given by its indicator `τ`, and the empty and the full set stand for `+` and `-`. -/
def u (τ : B → ZMod 2) : (B → ZMod 2) → ℝ :=
  if τ = 0 then 1
  else if τ = 1 then ϖ D • asSign fun z => ∏ i, z i
  else (ϖ D ^ ∑ i ∈ Cube.ones τ, ω i) • (1 - monomial (Cube.ones τ))

variable {ω} (total : ∑ i, ω i = D + 1)
include total

omit [DecidableEq B] in
theorem full_ne_empty : (1 : B → ZMod 2) ≠ 0 := by
  obtain ⟨i, -⟩ := nonempty_of_sum_ne_zero (total.trans_ne D.succ_ne_zero)
  exact fun h => one_ne_zero (congrFun h i)

/-- `j u₊ = u₋ / ϖ`, `j u₋ = ϖ u₊`, and `j` fixes the others. -/
theorem sign_mul_u (τ : B → ZMod 2) : (asSign fun z => ∏ i, z i) * u D ω τ = ϖ D ^ (-step τ) • u D ω (Equiv.swap 0 1 τ) := by
  have ne := full_ne_empty total
  by_cases plus : τ = 0
  · simp [u, step, plus, ne, ne.symm, ϖ_ne_zero]
  by_cases minus : τ = 1
  · funext z
    simp [u, step, minus, ne, asSign, mul_left_comm _ (ϖ D)]
  · simp only [u, step, Equiv.swap_apply_of_ne_of_ne plus minus, ite_eq_right plus, ite_eq_right minus, asSign_eq, asBit_prod, mul_smul_comm,
      smul_mul_assoc, mul_sub, sub_mul, one_mul, mul_one, monomial_mul, union_eq_left.2 (subset_univ _)]
    simp

variable [NeZero D]

/-- Up to a constant, each basis vector is minus a weighted monomial. -/
theorem u_add_weighted (τ : B → ZMod 2) : ∃ r ∈ 𝓡 D, u D ω τ + weighted D ω (Cube.ones τ) = r • 1 := by
  unfold u
  split_ifs with plus minus
  · exact ⟨1 + 1, add_mem (one_mem _) (one_mem _), by rw [Cube.ones_eq_empty.2 plus, weighted_empty]; module⟩
  · refine ⟨ϖ D, ϖ_mem, ?_⟩
    rw [show Cube.ones τ = univ from eq_univ_of_forall (by simp [minus]), weighted, total, pow_succ, ϖ_pow, asSign_eq, asBit_prod]
    module
  · exact ⟨_, ϖ_pow_mem (∑ i ∈ Cube.ones τ, ω i), by rw [weighted]; module⟩

/-- So the basis spans the ring `Λ` of the weighted monomials. -/
theorem span_u : span (𝓡 D) (Set.range (u D ω)) = span (𝓡 D) (Set.range (weighted D ω)) := by
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
  · rintro _ ⟨τ, rfl⟩
    obtain ⟨r, hr, eq⟩ := u_add_weighted total τ
    rw [eq_sub_of_add_eq eq]
    exact sub_mem (smul_mem_of_mem hr (subset_span ⟨∅, weighted_empty ω⟩)) (subset_span ⟨_, rfl⟩)
  · rintro _ ⟨S, rfl⟩
    obtain ⟨τ, rfl⟩ := Cube.ones_bijective.2 S
    obtain ⟨r, hr, eq⟩ := u_add_weighted total τ
    rw [eq_sub_of_add_eq' eq]
    exact sub_mem (smul_mem_of_mem hr (subset_span ⟨0, ite_eq_left rfl⟩)) (subset_span ⟨_, rfl⟩)

/-- This is the ring in the statement of Lemma 7.2. -/
theorem span_u_eq_weightedSpan : span (𝓡 D) (Set.range (u D ω)) = weightedSpan D ω := by
  simp only [span_u total, weightedSpan, prod_mul_distrib, prod_pow_eq_pow_sum]
  rfl

theorem weighted_mem (S : Finset B) : weighted D ω S ∈ span (𝓡 D) (Set.range (u D ω)) := (span_u total).ge (subset_span ⟨S, rfl⟩)

/-- The adapted basis for the AND of one block. -/
def basis : AdaptedBasis D fun z : B → ZMod 2 => ∏ i, z i where
  u := u D ω
  δ := step
  bar := Equiv.swap 0 1
  bar_bar := Equiv.swap_apply_self 0 1
  δ_bar τ := by simp only [step, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right, neg_sub]
  sign_mul := sign_mul_u total
  spans := top_le_iff.1 <| span_monomial.ge.trans <| span_le.2 <| Set.range_subset_iff.2 fun S =>
    (smul_mem_iff _ (pow_ne_zero _ ϖ_ne_zero)).1 (span_subset_span (𝓡 D) ℝ _ (weighted_mem total S))
  one_mem := weighted_empty (D := D) ω ▸ weighted_mem total ∅
  mul_mem σ τ := by
    refine (span_u total).ge (mul_mem_span (fun S T => ?_) ((span_u total).le (subset_span ⟨σ, rfl⟩))
      ((span_u total).le (subset_span ⟨τ, rfl⟩)))
    rw [weighted_mul]
    exact smul_mem_of_mem (ϖ_pow_mem _) (subset_span ⟨_, rfl⟩)

end Block

/-! ## Many blocks -/

variable {X : Type} [Fintype X] {m : ℕ}

/-- A product of combinations is a combination of products. -/
theorem prod_mem_span {R : Type} [CommRing R] [Algebra R ℝ] {u : Fin m → X → X → ℝ} {g : Fin m → X → ℝ}
    (h : ∀ i, g i ∈ span R (Set.range (u i))) :
    (fun z : Fin m → X => ∏ i, g i (z i)) ∈ span R (Set.range fun τ z : Fin m → X => ∏ i, u i (τ i) (z i)) := by
  choose a ha using fun i => (mem_span_range_iff_exists_fun R).1 (h i)
  refine (mem_span_range_iff_exists_fun R).2 ⟨fun τ => ∏ i, a i (τ i), funext fun z => ?_⟩
  simp only [← ha, Finset.sum_apply, Pi.smul_apply]
  simp only [Algebra.smul_def, Fintype.prod_sum, prod_mul_distrib, map_prod]

variable [DecidableEq X] {f : X → ZMod 2} (b : Fin m → AdaptedBasis D f)

/-- The adapted basis for the sum of `m` copies of `f` on disjoint variables. -/
def AdaptedBasis.product : AdaptedBasis D fun z : Fin m → X => ∑ i, f (z i) where
  u τ z := ∏ i, (b i).u (τ i) (z i)
  δ τ := ∑ i, (b i).δ (τ i)
  bar τ i := (b i).bar (τ i)
  bar_bar τ := by simp [bar_bar]
  δ_bar τ := by simp [δ_bar]
  sign_mul τ := funext fun z => by
    have block (i) : bitSign (f (z i)) * (b i).u (τ i) (z i) = ϖ D ^ (-(b i).δ (τ i)) * (b i).u ((b i).bar (τ i)) (z i) :=
      congrFun ((b i).sign_mul (τ i)) (z i)
    have exponents (n : Fin m → ℤ) : ϖ D ^ (-∑ i, n i) = ∏ i, ϖ D ^ (-n i) := by
      simp only [← sum_neg_distrib, ← Real.rpow_intCast, Int.cast_sum, Real.rpow_sum_of_pos ϖ_pos]
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, asSign, bitSign_sum, exponents, ← prod_mul_distrib, block]
  spans := eq_top_of_indicators fun a => by
    convert prod_mem_span (g := fun i x => if x = a i then 1 else 0) fun i => (b i).spans.ge mem_top using 2
    simp [prod_boole, funext_iff]
  one_mem := by
    convert prod_mem_span fun i => (b i).one_mem using 1
    exact funext fun z => by simp
  mul_mem σ τ := by
    convert prod_mem_span fun i => (b i).mul_mem (σ i) (τ i) using 1
    exact funext fun z => prod_mul_distrib.symm

theorem AdaptedBasis.comp_mem_product {g : X → ℝ} (i : Fin m) (hg : g ∈ (b i).Λ) : (fun z => g (z i)) ∈ (product b).Λ := by
  have : (fun z => ∏ j, (if j = i then g else 1) (z j)) ∈ (product b).Λ :=
    prod_mem_span (R := 𝓡 D) (u := fun j => (b j).u) fun j => by split_ifs with h; exacts [h ▸ hg, (b j).one_mem]
  simpa [ite_apply] using this

end AC0OfParities
