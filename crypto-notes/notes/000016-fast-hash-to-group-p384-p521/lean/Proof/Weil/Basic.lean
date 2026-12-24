import Proof.Weil.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic

/-! # Frobenius on points, and the character of the prime field -/
namespace HashToGroup.Proof.Weil
open NistP WeierstrassCurve

theorem mem_range_of_pow {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] {x : K}
    (hx : x ^ p = x) : ∃ z : ZMod p, algebraMap (ZMod p) K z = x := by
  classical
  open Polynomial in
  have h1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hne : (X ^ p - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K h1
  have hdeg : (X ^ p - X : K[X]).natDegree = p := FiniteField.X_pow_card_sub_X_natDegree_eq K h1
  set S := Finset.univ.image (algebraMap (ZMod p) K)
  have hS : S.card = p := by
    rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) K).injective, Finset.card_univ, ZMod.card]
  have hsub : S ⊆ (X ^ p - X : K[X]).roots.toFinset := by
    intro y hy
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy
    simp [hne, ← map_pow, ZMod.pow_card]
  have hle : (X ^ p - X : K[X]).roots.toFinset.card ≤ S.card := by
    rw [hS]; exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdeg.le)
  have heq := Finset.eq_of_subset_of_card_le hsub hle
  have : x ∈ S := by rw [heq]; simp [hne, hx]
  obtain ⟨z, -, hz⟩ := Finset.mem_image.1 this
  exact ⟨z, hz⟩

section Map
variable {K L : Type*} [Field K] [Field L] {a b : K} {a' b' : L} (φ : K →+* L) (ha : φ a = a') (hb : φ b = b')

theorem mapFun_zero : mapFun φ ha hb 0 = 0 := rfl

theorem isAff_mapFun {P : Pt a b} {x y : K} (h : IsAff P x y) : IsAff (mapFun φ ha hb P) (φ x) (φ y) := by
  obtain ⟨h, rfl⟩ := h
  exact ⟨_, rfl⟩

theorem mapFun_injective : Function.Injective (mapFun φ ha hb) := by
  intro P Q h
  rcases P with _ | ⟨x, y, hP⟩ <;> rcases Q with _ | ⟨x', y', hQ⟩
  · rfl
  · simp [mapFun] at h
  · simp [mapFun] at h
  · simp only [mapFun, Affine.Point.some.injEq] at h
    obtain rfl := φ.injective h.1
    obtain rfl := φ.injective h.2
    rfl

theorem mapFun_neg (P : Pt a b) : mapFun φ ha hb (-P) = -mapFun φ ha hb P := by
  by_cases h : P = 0
  · subst h; rfl
  · obtain ⟨x, y, hP⟩ := exists_isAff h
    have h1 := isAff_mapFun φ ha hb hP.neg
    rw [map_neg] at h1
    exact h1.point_eq (isAff_mapFun φ ha hb hP).neg

theorem mapFun_add [DecidableEq K] [DecidableEq L] (P Q : Pt a b) :
    mapFun φ ha hb (P + Q) = mapFun φ ha hb P + mapFun φ ha hb Q := by
  by_cases hP0 : P = 0
  · subst hP0; rw [zero_add, mapFun_zero, zero_add]
  by_cases hQ0 : Q = 0
  · subst hQ0; rw [add_zero, mapFun_zero, add_zero]
  obtain ⟨x₁, y₁, hP⟩ := exists_isAff hP0
  obtain ⟨x₂, y₂, hQ⟩ := exists_isAff hQ0
  have hP' := isAff_mapFun φ ha hb hP
  have hQ' := isAff_mapFun φ ha hb hQ
  by_cases hx : x₁ = x₂
  · rcases (hP.x_eq_iff hQ).1 hx with h | h
    · subst h
      by_cases hy : 2 * y₁ = 0
      · rw [hP.add_self_eq_zero_iff.2 hy, mapFun_zero, hP'.add_self_eq_zero_iff.2]
        have := congrArg φ hy
        simpa [map_ofNat] using this
      · have hl : (3 * x₁ ^ 2 + a) / (2 * y₁) * (2 * y₁) = 3 * x₁ ^ 2 + a := div_mul_cancel₀ _ hy
        have h1 := isAff_mapFun φ ha hb (hP.double hy hl)
        have hy' : 2 * φ y₁ ≠ 0 := by
          intro h; apply hy; apply φ.injective; simpa [map_ofNat] using h
        have hl' : φ ((3 * x₁ ^ 2 + a) / (2 * y₁)) * (2 * φ y₁) = 3 * φ x₁ ^ 2 + a' := by
          have := congrArg φ hl
          simpa only [map_mul, map_add, map_pow, map_ofNat, ha] using this
        have h2 := hP'.double hy' hl'
        simp only [map_mul, map_sub, map_pow, map_ofNat] at h1
        exact h1.point_eq h2
    · subst h
      rw [neg_add_cancel, mapFun_zero, mapFun_neg, neg_add_cancel]
  · have hl : (y₁ - y₂) / (x₁ - x₂) * (x₁ - x₂) = y₁ - y₂ := div_mul_cancel₀ _ (sub_ne_zero.2 hx)
    have h1 := isAff_mapFun φ ha hb (hP.add hQ hx hl)
    have hl' : φ ((y₁ - y₂) / (x₁ - x₂)) * (φ x₁ - φ x₂) = φ y₁ - φ y₂ := by
      have := congrArg φ hl
      simpa only [map_mul, map_sub] using this
    have h2 := hP'.add hQ' (fun h => hx (φ.injective h)) hl'
    simp only [map_mul, map_sub, map_pow] at h1
    exact h1.point_eq h2

end Map

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [DecidableEq K]

theorem two_ne_of_ne (hp : p ≠ 2) : (2 : K) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff K p] at h2
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h2)

theorem half_pos (hp : p ≠ 2) : p / 2 ≠ 0 := by
  have := (Fact.out : p.Prime).two_le
  omega

/-- A nonzero element of the prime field has power `p / 2` equal to one or minus one. -/
theorem pow_half {z : K} (hp : p ≠ 2) (hz : z ^ p = z) (h0 : z ≠ 0) :
    z ^ (p / 2) = 1 ∨ z ^ (p / 2) = -1 := by
  have ho : p % 2 = 1 := ((Fact.out : p.Prime).eq_two_or_odd).resolve_left hp
  have e : p = p / 2 * 2 + 1 := by omega
  have h1 : (z ^ (p / 2)) ^ 2 = 1 := by
    apply mul_right_cancel₀ h0
    rw [← pow_mul, ← pow_succ, ← e, hz, one_mul]
  exact sq_eq_one_iff_of_ne_zero_aux h1
where
  sq_eq_one_iff_of_ne_zero_aux {w : K} (h : w ^ 2 = 1) : w = 1 ∨ w = -1 := by
    have : (w - 1) * (w + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h | h
    · left; linear_combination h
    · right; linear_combination h

theorem neg_one_ne_one' (hp : p ≠ 2) : (-1 : K) ≠ 1 := by
  intro h
  apply two_ne_of_ne (K := K) hp
  linear_combination -h

theorem chi_mul {z w : K} (hp : p ≠ 2) (hz : z ^ p = z) (hw : w ^ p = w) : chi p (z * w) = chi p z * chi p w := by
  have hn := neg_one_ne_one' (K := K) hp
  by_cases hz0 : z = 0
  · simp [chi, hz0]
  by_cases hw0 : w = 0
  · simp [chi, hw0]
  rcases pow_half hp hz hz0 with h | h <;> rcases pow_half hp hw hw0 with h' | h' <;>
    simp [chi, hz0, hw0, mul_pow, h, h', hn]

theorem chi_one : chi p (1 : K) = 1 := by simp [chi]

theorem chi_sq {z : K} (hp : p ≠ 2) (hz : z ^ p = z) (h0 : z ≠ 0) : chi p (z ^ 2) = 1 := by
  have : (z ^ 2) ^ (p / 2) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    rcases pow_half hp hz h0 with h | h <;> rw [h] <;> norm_num
  simp [chi, h0, this]

/-- On the prime field the character is the power `p / 2`. -/
theorem chi_cast {z : K} (hp : p ≠ 2) (hz : z ^ p = z) : ((chi p z : ℤ) : K) = z ^ (p / 2) := by
  by_cases h0 : z = 0
  · simp [chi, h0, half_pos hp]
  have hn := neg_one_ne_one' (K := K) hp
  rcases pow_half hp hz h0 with h | h <;> simp [chi, h0, h, hn]

namespace Data
variable (d : Data K p)

include d in
theorem p_ne_two : p ≠ 2 := by have := d.three_lt; omega

include d in
theorem two_ne : (2 : K) ≠ 0 := two_ne_of_ne d.p_ne_two

theorem nonsingular_of_eq {x y : K} (h : y ^ 2 = x ^ 3 + d.a * x + d.b) : (short d.a d.b).Nonsingular x y := by
  rw [Affine.nonsingular_iff']
  refine ⟨(short_equation_iff x y).2 h, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  simp only [short] at h1 h2
  have hy : y = 0 := by
    have : 2 * y = 0 := by linear_combination h2
    exact (mul_eq_zero.1 this).resolve_left d.two_ne
  apply d.disc
  subst hy
  have ha : d.a = -3 * x ^ 2 := by linear_combination -h1
  have hb : d.b = 2 * x ^ 3 := by rw [ha] at h; linear_combination -h
  rw [ha, hb]; ring

/-- Frobenius as a homomorphism. -/
noncomputable def frHom : d.P →+ d.P where
  toFun := d.fr
  map_zero' := rfl
  map_add' := mapFun_add _ _ _

theorem fr_injective : Function.Injective d.fr := mapFun_injective _ _ _

theorem isAff_iterate {P : d.P} {x y : K} (h : IsAff P x y) (k : ℕ) :
    IsAff (d.fr^[k] P) (x ^ p ^ k) (y ^ p ^ k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul, pow_mul]
    exact isAff_mapFun (frobenius K p) d.ha d.hb ih

theorem iterate_zero_pt (k : ℕ) : d.fr^[k] 0 = 0 := Function.iterate_fixed (show d.fr 0 = 0 from rfl) k

theorem iterate_add_pt (k : ℕ) (P Q : d.P) : d.fr^[k] (P + Q) = d.fr^[k] P + d.fr^[k] Q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact mapFun_add _ _ _ _ _

/-- The elements fixed by a positive power of Frobenius are finitely many. -/
theorem pow_fixed_finite {k : ℕ} (hk : 0 < k) : {x : K | x ^ p ^ k = x}.Finite := by
  have h1 : 1 < p ^ k := Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt
  have hne := FiniteField.X_pow_card_sub_X_ne_zero K h1
  refine (Polynomial.finite_setOf_isRoot hne).subset ?_
  intro x hx
  simp only [Set.mem_setOf_eq] at hx ⊢
  simp [Polynomial.IsRoot, hx]

theorem fix_finite {k : ℕ} (hk : 0 < k) : (fix d.fr k).Finite := by
  let f : d.P → Option (K × K) := fun P => match P with
    | .zero => none
    | .some x y _ => some (x, y)
  have hf : Function.Injective f := by
    intro P Q h
    rcases P with _ | ⟨x, y, hP⟩ <;> rcases Q with _ | ⟨x', y', hQ⟩
    · rfl
    · simp [f] at h
    · simp [f] at h
    · simp only [f, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  have hS := pow_fixed_finite (K := K) (p := p) hk
  have hT := ((hS.prod hS).image some).insert none
  refine (hT.preimage hf.injOn).subset ?_
  intro P hP
  rcases P with _ | ⟨x, y, h⟩
  · exact Set.mem_insert _ _
  · have h1 : IsAff (Affine.Point.some x y h : d.P) x y := ⟨h, rfl⟩
    have h2 := d.isAff_iterate h1 k
    have h3 : d.fr^[k] (Affine.Point.some x y h) = Affine.Point.some x y h := hP
    rw [h3] at h2
    have h4 := h2.unique h1
    exact Set.mem_insert_of_mem _ ⟨(x, y), ⟨h4.1, h4.2⟩, rfl⟩

theorem xf_fr (P : d.P) : d.xf (d.fr P) = d.xf P ^ p := by
  rcases P with _ | ⟨x, y, h⟩
  · show (1 : K) = 1 ^ p
    simp
  · show x ^ p - d.c = (x - d.c) ^ p
    rw [sub_pow_char, d.hc]

theorem prod_fixed {D : Multiset d.P} (h : D.map d.fr = D) : (D.map d.xf).prod ^ p = (D.map d.xf).prod := by
  conv_rhs => rw [← h, Multiset.map_map]
  rw [← Multiset.prod_map_pow]
  congr 1
  exact Multiset.map_congr rfl fun P _ => (d.xf_fr P).symm

theorem sum_fixed {D : Multiset d.P} (h : D.map d.fr = D) : d.fr D.sum = D.sum := by
  have := map_multiset_sum d.frHom D
  conv_rhs => rw [← h]
  exact this

theorem chiD_zero : d.chiD 0 = 1 := by simp [chiD, chi]

theorem chiD_add {D E : Multiset d.P} (hD : D.map d.fr = D) (hE : E.map d.fr = E) :
    d.chiD (D + E) = d.chiD D * d.chiD E := by
  unfold chiD
  rw [Multiset.map_add, Multiset.prod_add]
  exact chi_mul d.p_ne_two (d.prod_fixed hD) (d.prod_fixed hE)

end Data
end HashToGroup.Proof.Weil
