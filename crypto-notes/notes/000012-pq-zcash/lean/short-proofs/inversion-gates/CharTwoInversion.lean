import Mathlib
open Finset
namespace InversionGateFacts

/-! ## Inversion in characteristic 2 -/
section InverseFold
variable {F : Type*} [Field F] [CharP F 2]

theorem sq_inj {a b : F} (h : a ^ 2 = b ^ 2) : a = b := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have : (a - b) ^ 2 = 0 := by linear_combination h + (b ^ 2 - a * b) * h2
  exact sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp this)

theorem sqrt_exists [Finite F] : ∃ sq : F → F, ∀ z, sq z ^ 2 = z := by
  have hinj : Function.Injective (fun a : F => a ^ 2) := fun a b h => sq_inj h
  have hsur := Finite.injective_iff_surjective.mp hinj
  choose sq h using hsur
  exact ⟨sq, h⟩

/-- Inversion with 0 -> 0 (Lean's x⁻¹) has width 2 with the shared operand x. -/
theorem inversion_width_two (sq : F → F) (hs : ∀ z, sq z ^ 2 = z) (x y : F) :
    y = x⁻¹ ↔ (x * sq y = sq x ∧ x * y ^ 2 = y) := by
  have h1 : x * sq y = sq x ↔ x ^ 2 * y = x := by
    constructor
    · intro h
      have := congrArg (· ^ 2) h
      simp only [mul_pow, hs] at this
      exact this
    · intro h
      apply sq_inj
      rw [mul_pow, hs, hs, h]
  rw [h1]
  by_cases hx : x = 0
  · subst hx
    simp [eq_comm]
  · constructor
    · rintro rfl
      constructor <;> field_simp
    · rintro ⟨h, -⟩
      have : x * y = 1 := by
        apply mul_left_cancel₀ hx
        linear_combination h
      exact eq_inv_of_mul_eq_one_right this

variable {K : Type*} [Field K] [Algebra F K]

def Y (sq : F → F) (be : K) (y : F) : K := algebraMap F K (sq y) + be * algebraMap F K (y ^ 2)
def R (sq : F → F) (be : K) (x y : F) : K := algebraMap F K (sq x) + be * algebraMap F K y

omit [CharP F 2] in
theorem fold_err (sq : F → F) (be : K) (x y : F) :
    algebraMap F K x * Y sq be y - R sq be x y
      = algebraMap F K (x * sq y - sq x) + be * algebraMap F K (x * y ^ 2 - y) := by
  simp only [Y, R, map_sub, map_mul]; ring

/-- completeness of the one-product test, every be -/
theorem fold_complete (sq : F → F) (hs : ∀ z, sq z ^ 2 = z) (be : K) (x : F) :
    algebraMap F K x * Y sq be x⁻¹ = R sq be x x⁻¹ := by
  obtain ⟨h1, h2⟩ := (inversion_width_two sq hs x x⁻¹).mp rfl
  rw [← sub_eq_zero, fold_err, h1, h2]; simp

/-- Any constant be outside F makes the one-product test exact -/
theorem fold_const (sq : F → F) (hs : ∀ z, sq z ^ 2 = z) (be : K)
    (hbe : be ∉ Set.range (algebraMap F K)) (x y : F) :
    algebraMap F K x * Y sq be y = R sq be x y ↔ y = x⁻¹ := by
  constructor
  · intro h
    rw [← sub_eq_zero, fold_err] at h
    rw [inversion_width_two sq hs]
    by_cases h2 : x * y ^ 2 - y = 0
    · rw [h2] at h
      simp only [map_zero, mul_zero, add_zero, map_eq_zero] at h
      exact ⟨sub_eq_zero.mp h, sub_eq_zero.mp h2⟩
    · exfalso
      apply hbe
      refine ⟨-(x * sq y - sq x) / (x * y ^ 2 - y), ?_⟩
      have h3 : algebraMap F K (x * y ^ 2 - y) ≠ 0 := (map_ne_zero _).mpr h2
      rw [map_div₀, map_neg, div_eq_iff h3]
      linear_combination -h
  · rintro rfl
    exact fold_complete sq hs be x

/-- random be: a false gate passes for at most one be -/
theorem fold_rand (sq : F → F) (hs : ∀ z, sq z ^ 2 = z) (x y : F) (hf : y ≠ x⁻¹) (b1 b2 : K)
    (h1 : algebraMap F K x * Y sq b1 y = R sq b1 x y)
    (h2 : algebraMap F K x * Y sq b2 y = R sq b2 x y) : b1 = b2 := by
  rw [← sub_eq_zero, fold_err] at h1 h2
  by_cases h : x * y ^ 2 - y = 0
  · exfalso
    rw [h] at h1
    simp only [map_zero, mul_zero, add_zero, map_eq_zero] at h1
    exact hf ((inversion_width_two sq hs x y).mpr ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h⟩)
  · have h3 : algebraMap F K (x * y ^ 2 - y) ≠ 0 := (map_ne_zero _).mpr h
    apply mul_right_cancel₀ h3
    linear_combination h1 - h2
end InverseFold

/-! ## The identity Tpoly -/
section MomentIdentity
open MvPolynomial
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def mom (u : ι → K) (e : ℕ) : MvPolynomial ι K := ∑ i, C (u i) * X i ^ e
noncomputable def Tpoly (u : ι → K) : MvPolynomial ι K := mom u 1 * mom u 2 - mom u 3

omit [DecidableEq ι] in
theorem aeval_mom {A : Type*} [CommRing A] [Algebra K A] (u : ι → K) (e : ℕ) (g : ι → A) :
    aeval g (mom u e) = ∑ i, algebraMap K A (u i) * g i ^ e := by
  simp [mom, map_sum]

/-- no bit hypothesis: the identity forces idempotent, pairwise orthogonal entries -/
theorem T_iff (u : ι → K) :
    Tpoly u = 0 ↔ (∀ i, u i * u i = u i) ∧ ∀ i j, i ≠ j → u i * u j = 0 := by
  constructor
  · intro h
    constructor
    · intro i
      have key : ∀ e, e ≠ 0 → aeval (fun l => if l = i then (1 : K) else 0) (mom u e) = u i := by
        intro e he
        rw [aeval_mom, Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [hb, he]
        · simp
      have := congrArg (aeval (fun l => if l = i then (1 : K) else 0)) h
      rw [Tpoly, map_sub, map_mul, key 1 (by norm_num), key 2 (by norm_num), key 3 (by norm_num),
        map_zero] at this
      exact sub_eq_zero.mp this
    · intro i j hij
      let g : ι → Polynomial K := fun l => if l = i then Polynomial.X else if l = j then 1 else 0
      have key : ∀ e, e ≠ 0 → aeval g (mom u e)
          = Polynomial.C (u i) * Polynomial.X ^ e + Polynomial.C (u j) := by
        intro e he
        rw [aeval_mom, Finset.sum_eq_add i j hij]
        · simp [g, hij.symm]
        · intro b _ hb; simp [g, hb.1, hb.2, he]
        · simp
        · simp
      have h1 := congrArg (aeval g) h
      rw [Tpoly, map_sub, map_mul, key 1 (by norm_num), key 2 (by norm_num), key 3 (by norm_num),
        map_zero] at h1
      have h2 := congrArg (fun p => Polynomial.eval 0 (Polynomial.derivative p)) h1
      simpa using h2
  · rintro ⟨h1, h2⟩
    rw [Tpoly, sub_eq_zero, mom, mom, mom, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · have : (C (u i) : MvPolynomial ι K) * C (u i) = C (u i) := by rw [← map_mul, h1]
      linear_combination (X i ^ 3) * this
    · intro b _ hb
      have : (C (u i) : MvPolynomial ι K) * C (u b) = 0 := by
        rw [← map_mul, h2 i b hb.symm, map_zero]
      linear_combination (X i * X b ^ 2) * this
    · simp

theorem bit_weight_identity [DecidableEq K] (u : ι → K) (hb : ∀ i, u i = 0 ∨ u i = 1) :
    (univ.filter fun i => u i ≠ 0).card ≤ 1 ↔ mom u 1 * mom u 2 = mom u 3 := by
  rw [← sub_eq_zero]
  change _ ↔ Tpoly u = 0
  rw [T_iff, Finset.card_le_one]
  constructor
  · intro h
    refine ⟨fun i => by rcases hb i with h | h <;> simp [h], fun i j hij => ?_⟩
    by_contra hc
    rw [mul_eq_zero, not_or] at hc
    exact hij (h i (by simp [hc.1]) j (by simp [hc.2]))
  · rintro ⟨-, h⟩ a ha b hb'
    by_contra hc
    have := h a b hc
    simp only [mem_filter, mem_univ, true_and] at ha hb'
    exact mul_ne_zero ha hb' this

/-- parity fixes the weight: identity + sum = 1 iff one-hot (no bit hypothesis) -/
theorem onehot_iff (u : ι → K) :
    (Tpoly u = 0 ∧ ∑ i, u i = 1) ↔ ∃ i, u = Pi.single i 1 := by
  rw [T_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, hs⟩
    have : ∃ i, u i ≠ 0 := by
      by_contra hc
      push Not at hc
      simp [hc] at hs
    obtain ⟨i, hi⟩ := this
    refine ⟨i, funext fun j => ?_⟩
    by_cases hj : j = i
    · subst hj
      have : u j = 1 := mul_left_cancel₀ hi (by rw [h1, mul_one])
      simp [this]
    · have := (mul_eq_zero.mp (h2 j i hj)).resolve_right hi
      simp [this, hj]
  · rintro ⟨i, rfl⟩
    refine ⟨⟨fun j => ?_, fun a b hab => ?_⟩, by simp⟩
    · by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    · by_cases ha : a = i
      · subst ha; simp [hab.symm]
      · simp [ha]

omit [DecidableEq ι] in
theorem mom_deg (u : ι → K) (e : ℕ) : (mom u e).totalDegree ≤ e := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  simp [totalDegree_X_pow]

omit [DecidableEq ι] in
theorem T_deg (u : ι → K) : (Tpoly u).totalDegree ≤ 3 := by
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) (mom_deg u 3))
  have := mom_deg u 1
  have := mom_deg u 2
  omega

/-- random al in K^n: a vector that is not a weight<=1 bit vector passes w.p. <= 3/|K| -/
theorem T_error [Fintype K] [DecidableEq K] {n : ℕ} (u : Fin n → K) (hu : Tpoly u ≠ 0) :
    ((univ.filter fun al : Fin n → K =>
        (∑ i, u i * al i) * (∑ i, u i * al i ^ 2) = ∑ i, u i * al i ^ 3).card : ℚ≥0)
      / (Fintype.card K : ℚ≥0) ^ n ≤ 3 / (Fintype.card K : ℚ≥0) := by
  have h := MvPolynomial.schwartz_zippel_totalDegree hu (univ : Finset K)
  have he : (univ.filter fun al : Fin n → K =>
        (∑ i, u i * al i) * (∑ i, u i * al i ^ 2) = ∑ i, u i * al i ^ 3)
      = (Fintype.piFinset fun _ : Fin n => (univ : Finset K)).filter fun f => eval f (Tpoly u) = 0 := by
    ext al
    simp [Tpoly, mom, sub_eq_zero]
  rw [he]
  refine le_trans (by simpa using h) ?_
  gcongr
  exact_mod_cast T_deg u

/-- a read by one-hot u, v returns the entry; lanes (u_p,(Tv)_p); weights c^T T -/
theorem read_entry {κ : Type*} [Fintype κ] [DecidableEq κ] (T : Matrix ι κ K) (i : ι) (j : κ) :
    ∑ p, (Pi.single i 1 : ι → K) p * (T.mulVec (Pi.single j 1)) p = T i j := by
  simp [Pi.single_apply]

omit [DecidableEq ι] in
theorem read_linear {κ : Type*} [Fintype κ] (T : Matrix ι κ K) (c : ι → K) (v : κ → K) :
    ∑ p, c p * (T.mulVec v) p = ∑ q, (Matrix.vecMul c T) q * v q :=
  Matrix.dotProduct_mulVec c T v
end MomentIdentity

end InversionGateFacts
#print axioms InversionGateFacts.sq_inj
#print axioms InversionGateFacts.sqrt_exists
#print axioms InversionGateFacts.inversion_width_two
#print axioms InversionGateFacts.fold_err
#print axioms InversionGateFacts.fold_complete
#print axioms InversionGateFacts.fold_const
#print axioms InversionGateFacts.fold_rand
#print axioms InversionGateFacts.aeval_mom
#print axioms InversionGateFacts.T_iff
#print axioms InversionGateFacts.bit_weight_identity
#print axioms InversionGateFacts.onehot_iff
#print axioms InversionGateFacts.mom_deg
#print axioms InversionGateFacts.T_deg
#print axioms InversionGateFacts.T_error
#print axioms InversionGateFacts.read_entry
#print axioms InversionGateFacts.read_linear
