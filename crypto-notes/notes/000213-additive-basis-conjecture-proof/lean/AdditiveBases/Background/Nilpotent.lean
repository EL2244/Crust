import Mathlib
/-!
# Nilpotent elements of a commutative algebra

The pigeonhole principle behind Olson's lemma, in the forms that we need.
`M ^ k` is the span of the products of `k` members of `M`.
-/
namespace AdditiveBases
open Finset Submodule
variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] {M : Submodule R A}

/-- If `xᵢ ^ (rᵢ + 1) = 0` for all `i`, then every product of `∑ rᵢ + 1` combinations of the `xᵢ` is zero, since every term
has too high a power of some `xᵢ`. -/
theorem span_pow_eq_zero [Fintype ι] {x : ι → A} {r : ι → ℕ} (h : ∀ i, x i ^ (r i + 1) = 0) :
    span R (Set.range x) ^ (∑ i, r i + 1) = 0 := by
  classical
  suffices ∀ s : Finset ι, span R (x '' s) ^ (∑ i ∈ s, r i + 1) = 0 by simpa only [coe_univ, Set.image_univ] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have single : span R {x i} ^ (r i + 1) = 0 := by simp [span_pow, h]
    rw [coe_insert, Set.image_insert_eq, span_insert, ← Submodule.add_eq_sup, sum_insert hi]
    exact (Commute.all _ _).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero single ih (by omega)

/-- The same for the image of a finite-dimensional space, if all its members have `x ^ (r + 1) = 0`. -/
theorem range_pow_eq_zero {F V : Type*} [Field F] [Algebra F A] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (φ : V →ₗ[F] A) {r : ℕ} (h : ∀ a, φ a ^ (r + 1) = 0) {W : Submodule F V} (hW : W ≤ LinearMap.ker φ) :
    LinearMap.range φ ^ (r * Module.finrank F (V ⧸ W) + 1) = 0 := by
  let z := Module.finBasis F (V ⧸ W)
  have nil := span_pow_eq_zero (R := F) (x := W.liftQ φ hW ∘ z) (r := fun _ => r) fun i => by
    obtain ⟨a, ha⟩ := W.mkQ_surjective (z i)
    rw [Function.comp_apply, ← ha]
    exact h a
  rwa [Set.range_comp, ← map_span, z.span_eq, Submodule.map_top, range_liftQ, sum_const, card_fin, smul_eq_mul,
    Nat.mul_comm] at nil

theorem prod_mem_pow {a : ι → A} {T : Finset ι} (ha : ∀ e ∈ T, a e ∈ M) : ∏ e ∈ T, a e ∈ M ^ #T := by
  simpa using SetLike.prod_mem_graded (M ^ · : ℕ → _) (fun _ => 1) a (F := T) (by simpa using ha)

theorem eq_zero_of_mem_pow {d k : ℕ} (nil : M ^ (d + 1) = 0) (long : d < k) {a : A} (ha : a ∈ M ^ k) : a = 0 := by
  rwa [pow_eq_zero_of_le long nil, zero_eq_bot, mem_bot] at ha

/-- The pigeonhole principle modulo an ideal `J` that contains the images of the vectors in `S`. -/
theorem mem_ideal_of_mem_pow {F V : Type*} [Field F] [Algebra F A] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (φ : V →ₗ[F] A) (J : Ideal A) {r d : ℕ} (h : ∀ a, φ a ^ (r + 1) ∈ J) {S : Set V} (hS : ∀ a ∈ S, φ a ∈ J)
    (long : r * Module.finrank F (V ⧸ span F S) < d) {f : A} (hf : f ∈ LinearMap.range φ ^ d) : f ∈ J := by
  let reduce := Ideal.Quotient.mkₐ F J
  have zero {g : A} : reduce g = 0 ↔ g ∈ J := Ideal.Quotient.eq_zero_iff_mem
  have nil := range_pow_eq_zero (reduce.toLinearMap ∘ₗ φ) (r := r) (fun a => (map_pow reduce _ _).symm.trans (zero.2 (h a)))
    (W := span F S) (span_le.2 fun a ha => zero.2 (hS a ha))
  refine zero.1 (eq_zero_of_mem_pow nil long ?_)
  rw [LinearMap.range_comp, ← Submodule.map_pow]
  exact Submodule.mem_map_of_mem (f := reduce.toLinearMap) hf

/-- Changing each of `k` factors by a term of order 2 changes their product by a term of order `k + 1`. -/
theorem prod_sub_prod_mem_pow {a b : ι → A} (ha : ∀ e, a e ∈ M) (hb : ∀ e, b e ∈ M) (close : ∀ e, a e - b e ∈ M ^ 2)
    (T : Finset ι) : ∏ e ∈ T, a e - ∏ e ∈ T, b e ∈ M ^ (#T + 1) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    have expand : ∏ e ∈ insert i T, a e - ∏ e ∈ insert i T, b e =
        (∏ e ∈ T, a e - ∏ e ∈ T, b e) * a i + (∏ e ∈ T, b e) * (a i - b i) := by
      rw [prod_insert hi, prod_insert hi]; ring
    rw [expand, card_insert_of_notMem hi]
    refine add_mem ?_ ?_
    · rw [pow_succ]; exact Submodule.mul_mem_mul ih (ha i)
    · rw [pow_add M #T 2]; exact Submodule.mul_mem_mul (prod_mem_pow fun e _ => hb e) (close i)

/-- **Multiply for as long as possible.** Suppose that `a` has the property `P`, but loses it when multiplied by `k` members of
`M`. Then something has the property and loses it when multiplied by any one of the factors `x i ∈ M`. -/
theorem exists_stuck (P : A → Prop) {x : ι → A} (hx : ∀ i, x i ∈ M) {a : A} (start : P a) {k : ℕ}
    (ends : ∀ m ∈ M ^ k, ¬ P (m * a)) : ∃ b, P b ∧ ∀ i, ¬ P (x i * b) := by
  by_contra! forever
  have extend (k : ℕ) : ∃ m ∈ M ^ k, P (m * a) := by
    induction k with
    | zero => exact ⟨1, Submodule.one_le.1 (pow_zero M).ge, by rwa [one_mul]⟩
    | succ k ih =>
      obtain ⟨m, hm, h⟩ := ih
      obtain ⟨i, hi⟩ := forever _ h
      exact ⟨x i * m, pow_succ' M k ▸ Submodule.mul_mem_mul (hx i) hm, by rwa [mul_assoc]⟩
  obtain ⟨m, hm, h⟩ := extend k
  exact ends m hm h

end AdditiveBases
