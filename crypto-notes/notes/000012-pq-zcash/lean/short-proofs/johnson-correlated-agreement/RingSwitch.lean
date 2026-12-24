import Mathlib
open Finset
namespace LeafProofGame
open Polynomial
variable {F : Type*} [Field F]

/-- An affine 2-linearised polynomial c + Σ d_j X^(2^(e j)), with distinct exponents e j ≤ m and d ≠ 0,
has at most 2^m roots (any field). -/
theorem lin_roots {J : Type*} [Fintype J] (e : J → ℕ) (he : Function.Injective e) (m : ℕ)
    (hm : ∀ j, e j ≤ m) (c : F) (d : J → F) (hd : d ≠ 0) (Z : Finset F)
    (hZ : ∀ z ∈ Z, c + ∑ j, d j * z ^ 2 ^ e j = 0) : #Z ≤ 2 ^ m := by
  classical
  let p : F[X] := C c + ∑ j, C (d j) * X ^ 2 ^ e j
  obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hd
  have hp : p ≠ 0 := by
    intro h0
    have : p.coeff (2 ^ e j0) = d j0 := by
      simp only [p, coeff_add, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
      rw [coeff_C_ne_zero (by positivity), zero_add, sum_eq_single j0]
      · simp
      · intro j _ hj
        have : ¬ (2 ^ e j0 = 2 ^ e j) := fun h =>
          hj (he (Nat.pow_right_injective le_rfl h)).symm
        simp [this]
      · simp
    rw [h0] at this
    exact hj0 (by simpa using this.symm)
  have hdeg : p.natDegree ≤ 2 ^ m := by
    apply natDegree_add_le_of_degree_le
    · simp
    · apply natDegree_sum_le_of_forall_le
      intro j _
      exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.pow_le_pow_right (by norm_num) (hm j))
  refine le_trans (card_le_degree_of_subset_roots ?_) hdeg
  intro z hz
  rw [mem_roots hp, IsRoot]
  simpa [p, eval_finset_sum] using hZ z hz

variable [CharP F 2]

theorem bit_pow {w : F} (h : w = 0 ∨ w = 1) (j : ℕ) : w ^ 2 ^ j = w := by
  rcases h with rfl | rfl
  · exact zero_pow (by positivity)
  · exact one_pow _

/-- Ring-switch identity. -/
theorem ring_switch {Xs I : Type*} [Fintype Xs] [Fintype I] (w : Xs → I → F)
    (hw : ∀ x i, w x i = 0 ∨ w x i = 1) (β γ : I → F) (j : ℕ) (hγ : ∀ i, γ i ^ 2 ^ j = β i)
    (wt : Xs → F) (sig : F) :
    (sig * ∑ i, γ i * ∑ x, wt x * w x i) ^ 2 ^ j
      = ∑ x, (sig * wt x) ^ 2 ^ j * ∑ i, w x i * β i := by
  haveI : ExpChar F 2 := ExpChar.prime Nat.prime_two
  rw [mul_pow, sum_pow_char_pow]
  simp_rw [mul_pow, sum_pow_char_pow, mul_pow, hγ, bit_pow (hw _ _), mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => by ring

/-- eq(r,x)^(2^j) = eq(r^(2^j), x) for Boolean x. -/
theorem eq_frob {B : Type*} [Fintype B] (r x : B → F) (hx : ∀ b, x b = 0 ∨ x b = 1) (j : ℕ) :
    (∏ b, (r b * x b + (1 - r b) * (1 - x b))) ^ 2 ^ j
      = ∏ b, (r b ^ 2 ^ j * x b + (1 - r b ^ 2 ^ j) * (1 - x b)) := by
  haveI : ExpChar F 2 := ExpChar.prime Nat.prime_two
  rw [← prod_pow]
  refine prod_congr rfl fun b _ => ?_
  rw [add_pow_expChar_pow, mul_pow, mul_pow, sub_pow_expChar_pow, sub_pow_expChar_pow, one_pow,
    bit_pow (hx b)]

/-- In characteristic 2, eq(a,b) = 1 + a + b. -/
theorem eq_char2 (a b : F) : a * b + (1 - a) * (1 - b) = 1 + a + b := by
  have h : (2 : F) = 0 := CharP.cast_eq_zero F 2
  linear_combination (a * b - a - b) * h

theorem frob_inj (j : ℕ) : Function.Injective (fun z : F => z ^ 2 ^ j) := by
  haveI : ExpChar F 2 := ExpChar.prime Nat.prime_two
  exact (iterateFrobenius F 2 j).injective

/-- Moore injectivity with inverse Frobenius roots: β has distinct subset sums (F2-independence),
γ j i is the 2^j-th root of β i; then s ↦ (Σ_i γ j i s_i)_j has trivial kernel over F. -/
theorem moore_inj (m : ℕ) (β : Fin (m + 1) → F)
    (hβ : Function.Injective (fun T : Finset (Fin (m + 1)) => ∑ i ∈ T, β i))
    (γ : Fin (m + 1) → Fin (m + 1) → F) (hγ : ∀ j i, γ j i ^ 2 ^ (j : ℕ) = β i)
    (s : Fin (m + 1) → F) (hs : ∀ j, ∑ i, γ j i * s i = 0) : s = 0 := by
  classical
  haveI : ExpChar F 2 := ExpChar.prime Nat.prime_two
  let δ : Fin (m + 1) → F := γ (Fin.last m)
  have hδ : ∀ i, δ i ^ 2 ^ m = β i := fun i => by simpa using hγ (Fin.last m) i
  have hg : ∀ j i, γ j i = δ i ^ 2 ^ (m - (j : ℕ)) := by
    intro j i
    apply frob_inj (j : ℕ)
    have : (j : ℕ) ≤ m := Nat.lt_succ_iff.mp j.2
    simp only
    rw [hγ, ← pow_mul, ← pow_add, Nat.sub_add_cancel this, hδ]
  have hinj : Function.Injective (fun T : Finset (Fin (m + 1)) => ∑ i ∈ T, δ i) := by
    intro T T' h
    apply hβ
    have := congrArg (fun z : F => z ^ 2 ^ m) h
    simpa [sum_pow_char_pow, hδ] using this
  have hdet : (Matrix.of γ).det ≠ 0 := by
    intro h0
    obtain ⟨c, hc, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    have hv' : ∀ i, ∑ j, c j * δ i ^ 2 ^ (m - (j : ℕ)) = 0 := by
      intro i
      have := congrFun hv i
      simpa [Matrix.vecMul, dotProduct, hg] using this
    have := lin_roots (fun j : Fin (m + 1) => m - (j : ℕ))
      (by intro a b h; have := a.2; have := b.2; simp only at h; ext; omega) m
      (fun j => Nat.sub_le _ _) 0 c hc
      (univ.image (fun T : Finset (Fin (m + 1)) => ∑ i ∈ T, δ i)) (by
        intro z hz
        obtain ⟨T, -, rfl⟩ := mem_image.mp hz
        simp_rw [zero_add, sum_pow_char_pow, mul_sum]
        rw [sum_comm]
        exact sum_eq_zero fun i _ => hv' i)
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_finset, Fintype.card_fin,
      pow_succ] at this
    have : 0 < 2 ^ m := by positivity
    omega
  apply Matrix.eq_zero_of_mulVec_eq_zero hdet
  funext j
  simpa [Matrix.mulVec, dotProduct] using hs j

open Classical in
/-- Two-challenge batching: with h = m+1 conjugates per half and (d,d') ≠ 0, at most 2^m |F|
pairs (σ,σ') satisfy c + Σ_{j<h} d_j σ^(2^j) + Σ_{j<h} d'_j σ'^(2^(h+j)) = 0. -/
theorem two_challenge [Fintype F] (m : ℕ) (c : F) (d d' : Fin (m + 1) → F) (h : d ≠ 0 ∨ d' ≠ 0) :
    #{p : F × F | c + ∑ j, d j * p.1 ^ 2 ^ (j : ℕ) + ∑ j, d' j * p.2 ^ 2 ^ (m + 1 + (j : ℕ)) = 0}
      ≤ 2 ^ m * Fintype.card F := by
  rcases h with h | h
  · rw [← card_univ]
    apply card_le_mul_card_image_of_maps_to (f := Prod.snd) (fun _ _ => mem_univ _)
    intro t _
    rw [← card_image_of_injOn (f := Prod.fst)]
    · apply lin_roots (fun j : Fin (m + 1) => (j : ℕ)) Fin.val_injective m
        (fun j => Nat.lt_succ_iff.mp j.2) (c + ∑ j, d' j * t ^ 2 ^ (m + 1 + (j : ℕ))) d h
      intro z hz
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
      simp only [mem_filter, mem_univ, true_and] at hp
      rw [← hp.2]; linear_combination hp.1
    · intro p hp q hq e
      simp only [coe_filter, Set.mem_setOf_eq] at hp hq
      exact Prod.ext e (hp.2.trans hq.2.symm)
  · rw [← card_univ]
    apply card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun _ _ => mem_univ _)
    intro t _
    rw [← card_image_of_injOn (f := fun p : F × F => p.2 ^ 2 ^ (m + 1))]
    · apply lin_roots (fun j : Fin (m + 1) => (j : ℕ)) Fin.val_injective m
        (fun j => Nat.lt_succ_iff.mp j.2) (c + ∑ j, d j * t ^ 2 ^ (j : ℕ)) d' h
      intro z hz
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
      simp only [mem_filter, mem_univ, true_and] at hp
      simp_rw [← pow_mul, ← pow_add]
      rw [← hp.2]; exact hp.1
    · intro p hp q hq e
      simp only [coe_filter, Set.mem_setOf_eq] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) (frob_inj (m + 1) e)

#print axioms lin_roots
#print axioms ring_switch
#print axioms eq_frob
#print axioms moore_inj
#print axioms two_challenge
end LeafProofGame
