import AffineExtractors.Fields.Basic

/-!
# Conjugates in progression are independent on every subspace

This is Section 6.2. The conjugates `x ^ 2 ^ j` sit on a circle of length `n`, and each is a linear function of the bits
of `x`. Whichever subspace of dimension `k` the adversary chooses, any `k` conjugates whose positions form an arithmetic
progression are linearly independent on it, because a relation among them would have too many solutions.

The proof counts solutions and sums by parts, where the paper bounds a kernel by division with remainder. Since a
progression may start anywhere, Lemma 6.5(i) is not needed.
-/

noncomputable section

namespace AffineExtractors

open Finset Module

/-- If `τ` fixes only 0 and 1, then a relation among `x, τ x, …, τ^[k - 1] x` has at most `2 ^ (k - 1)` solutions.
Dividing by one solution `v` and summing by parts gives a shorter relation for `τ (x / v) - x / v`, and this map is
two-to-one. -/
theorem eq_zero_of_many_solutions {K : Type*} [Field K] (τ : K →+* K) (fixed : ∀ x, τ x = x → x = 0 ∨ x = 1) {k : ℕ}
    {c : ℕ → K} {V : Finset K} (many : 2 ^ k < 2 * #V) (solves : ∀ x ∈ V, ∑ i ∈ range k, c i * τ^[i] x = 0) :
    ∀ i < k, c i = 0 := by
  classical
  induction k generalizing c V with
  | zero => simp
  | succ k ih =>
    obtain ⟨v, hv, ne⟩ := V.exists_mem_ne (by have := k.two_pow_pos; omega) 0
    let C (j : ℕ) := ∑ i ∈ range j, c i * τ^[i] v
    have parts (u : K) (j : ℕ) : ∑ i ∈ range j, C (i + 1) * τ^[i] (τ u - u) =
        C (j + 1) * τ^[j] u - ∑ i ∈ range (j + 1), c i * τ^[i] (v * u) := by
      induction j with
      | zero => simp [C, mul_assoc]
      | succ j ih =>
        rw [sum_range_succ, ih, sum_range_succ _ (j + 1), show C (j + 1 + 1) = C (j + 1) + _ from sum_range_succ ..,
          iterate_map_sub, iterate_map_mul τ (j + 1), Function.iterate_succ_apply τ j u]
        ring
    have two_to_one : #V ≤ 2 * #(V.image fun x => τ (x / v) - x / v) := card_le_mul_card_image _ _ fun _ hy => by
      obtain ⟨x, -, rfl⟩ := mem_image.1 hy
      refine (card_le_card fun x' hx' => ?_).trans (card_le_two (a := x) (b := v + x))
      have := fixed ((x' - x) / v) (by rw [sub_div, map_sub]; linear_combination (mem_filter.1 hx').2)
      simpa [ne, div_eq_one_iff_eq, sub_eq_iff_eq_add] using this
    have shorter := ih (c := fun i => C (i + 1)) (V := V.image fun x => τ (x / v) - x / v) (by omega) fun _ hy => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      rw [parts, mul_div_cancel₀ _ ne, solves x hx, show C (k + 1) = 0 from solves v hv, zero_mul, sub_zero]
    have zero : ∀ j ≤ k + 1, C j = 0
      | 0, _ => rfl
      | j + 1, le => (Nat.le_of_succ_le_succ le).lt_or_eq.elim (shorter j) fun e => e ▸ solves v hv
    intro i hi
    have last : C (i + 1) = C i + c i * τ^[i] v := sum_range_succ ..
    rw [zero i hi.le, zero (i + 1) hi, zero_add] at last
    exact (mul_eq_zero.1 last.symm).resolve_right fun h =>
      ne (τ.injective.iterate i (h.trans (iterate_map_zero τ i).symm))

namespace BinaryField

variable {n : ℕ} (𝕃 : BinaryField n) (U : Submodule 𝔽₂ (BitString n))

/-- The conjugate `x ^ 2 ^ j`, as a linear function of the bits of `x`. -/
def conjugate (j : ℕ) : BitString n →ₗ[𝔽₂] 𝕃 :=
  (iterateFrobenius 𝕃 2 j).toAddMonoidHom.toZModLinearMap 2 ∘ₗ 𝕃.ofBits.toLinearMap

theorem conjugate_apply (j : ℕ) (x : BitString n) : 𝕃.conjugate j x = 𝕃.ofBits x ^ 2 ^ j := rfl

/-- The linear form `p_j`: conjugate number `j` on the subspace `U`. -/
def conjugateOn (j : ℕ) : U →ₗ[𝔽₂] 𝕃 := 𝕃.conjugate j ∘ₗ U.subtype

/-- The conjugates form a circle. -/
theorem pow_two_pow_congr {i j : ℕ} (h : (i : ZMod n) = j) (x : 𝕃) : x ^ 2 ^ i = x ^ 2 ^ j := by
  have reduce (i : ℕ) : x ^ 2 ^ i = x ^ 2 ^ (i % n) := by
    conv_lhs => rw [← Nat.mod_add_div i n, pow_add, pow_mul, pow_mul 2, ← 𝕃.card_eq, FiniteField.pow_card_pow]
  rw [reduce i, reduce j, (ZMod.natCast_eq_natCast_iff' i j n).1 h]

theorem conjugateOn_congr {i j : ℕ} (h : (i : ZMod n) = j) : 𝕃.conjugateOn U i = 𝕃.conjugateOn U j :=
  LinearMap.ext fun _ => 𝕃.pow_two_pow_congr h _

/-- On a subspace of dimension `k`, the conjugates at `k` positions `a, a + u, a + 2u, …` are independent, provided that
the step `u` is invertible modulo `n`. -/
theorem progression_independent {u t : ℕ} (inverse : (u * t : ZMod n) = 1) (a : ℕ) :
    LinearIndependent 𝕃 fun i : Fin (finrank 𝔽₂ U) => 𝕃.conjugateOn U (a + u * i) := by
  classical
  let τ := iterateFrobenius 𝕃 2 u
  have iterate (i : ℕ) (x : 𝕃) : τ^[i] x = x ^ 2 ^ (u * i) := (iterateFrobenius_mul_apply 𝕃 2 u i x).symm
  have fixed (x : 𝕃) (h : τ x = x) : x = 0 ∨ x = 1 := by
    have square := (iterate t x).symm.trans (Function.iterate_fixed h t)
    rw [𝕃.pow_two_pow_congr (j := 1) (by simpa using inverse)] at square
    exact eq_zero_or_one_of_sq_eq_self square
  have card : #(univ.image (𝕃.conjugateOn U a)) = 2 ^ finrank 𝔽₂ U := by
    rw [card_image_of_injective (f := 𝕃.conjugateOn U a) _
      ((iterateFrobenius 𝕃 2 a).injective.comp (𝕃.ofBits.injective.comp Subtype.val_injective)),
      card_univ, Module.card_eq_pow_finrank (K := 𝔽₂), ZMod.card]
  refine Fintype.linearIndependent_iff.2 fun c relation i => ?_
  refine (dite_eq_left i.2).symm.trans <| eq_zero_of_many_solutions τ fixed
    (c := fun i => if h : i < finrank 𝔽₂ U then c ⟨i, h⟩ else 0) (V := univ.image (𝕃.conjugateOn U a))
    (by have := (finrank 𝔽₂ U).two_pow_pos; omega) (fun _ hy => ?_) i i.2
  obtain ⟨x, -, rfl⟩ := mem_image.1 hy
  simpa [sum_range, iterate, conjugateOn, conjugate_apply, ← pow_mul, ← pow_add] using LinearMap.congr_fun relation x

/-- **Lemma 6.5(ii).** A set of positions is independent if multiplication by some `t` coprime to `n` moves it into an
interval of `k` residues. -/
theorem interval_independent {t : ℕ} (coprime : t.Coprime n) (a : ZMod n) :
    LinearIndepOn 𝕃 (𝕃.conjugateOn U) {j | j < n ∧ ∃ i : Fin (finrank 𝔽₂ U), (t * j : ZMod n) = a + i.val} := by
  have : NeZero n := ⟨𝕃.pos.ne'⟩
  obtain ⟨u, inverse⟩ : ∃ u : ℕ, (u * t : ZMod n) = 1 :=
    ⟨(t : ZMod n)⁻¹.val, by rw [ZMod.natCast_zmod_val, mul_comm, ZMod.coe_mul_inv_eq_one t coprime]⟩
  generalize hI : {j | j < n ∧ ∃ i : Fin (finrank 𝔽₂ U), (t * j : ZMod n) = a + i.val} = I
  choose lt index moved using fun j : I => hI.ge j.2
  have position (j : I) : ((u * a.val + u * index j : ℕ) : ZMod n) = j.val := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_add, ← moved, ← mul_assoc,
      inverse, one_mul]
  have independent := (𝕃.progression_independent U inverse (u * a.val)).comp index fun j j' h => Subtype.ext <| by
    rw [← ZMod.val_cast_of_lt (lt j), ← ZMod.val_cast_of_lt (lt j'), ← position, ← position, h]
  rwa [Function.comp_def, funext fun j => 𝕃.conjugateOn_congr U (position j)] at independent

end BinaryField

end AffineExtractors
