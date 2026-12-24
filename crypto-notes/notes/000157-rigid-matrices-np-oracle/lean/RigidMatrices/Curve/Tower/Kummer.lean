import Mathlib
import Shared.Algebra.Fields.Subfields

/-!
# Roots in finite fields

Let `k` divide `|K| - 1`, and let `z` generate the units of the extension of `K` of degree `d` modulo `k`-th powers.
Then a `k`-th root `y` of `z` generates an extension of degree `k`, and the norm of `s - y` is `s ^ k - z`.
-/

noncomputable section

namespace RigidMatrices.Curve

open Finset Module Polynomial

variable {K L : Type} [Field K] [Fintype K] [Field L] [Algebra K L] {d k k' : ℕ} {y z : L}

theorem prod_sub_root_mul {ζ : L} (primitive : IsPrimitiveRoot ζ k) (pos : 0 < k) (a b : L) :
    ∏ i ∈ range k, (a - ζ ^ i * b) = a ^ k - b ^ k := by
  simpa [eval_prod] using congrArg (eval a) (X_pow_sub_C_eq_prod primitive pos (α := b) rfl).symm

variable (K) in
/-- `L` contains the extension of `K` of degree `d`, and `z` lies in it. -/
structure InExtension (d : ℕ) (z : L) : Prop where
  dvd : d ∣ finrank K L
  fixed : z ^ Fintype.card K ^ d = z

variable (K) in
/-- The norm from the extension of degree `d`: the product of the `d` conjugates. -/
def normFrom (d : ℕ) (z : L) : L := z ^ ∑ i ∈ range d, Fintype.card K ^ i

omit [Field K] [Algebra K L] in
/-- The norm can be taken in two steps. -/
theorem normFrom_mul_degree (d k : ℕ) (z : L) :
    normFrom K (d * k) z = normFrom K d (∏ i ∈ range k, z ^ Fintype.card K ^ (d * i)) := by
  rw [normFrom, normFrom, prod_pow_eq_pow_sum, ← pow_mul]
  congr 1
  induction k with
  | zero => simp
  | succ k ih => simp only [Nat.mul_succ, sum_range_add _ (d * k), ih, sum_range_succ, add_mul, pow_add, ← mul_sum]

omit [Algebra K L] in
/-- If `y ^ k = z` lies in the extension of degree `d`, then the Frobenius map of that extension multiplies `y` by a
root of unity, which is a power of the norm of `z`. -/
theorem conjugate_of_root (order : Fintype.card K - 1 = k' * k) (unity : (normFrom K d z ^ k') ^ k = 1)
    (root : y ^ k = z) (i : ℕ) : y ^ Fintype.card K ^ (d * i) = (normFrom K d z ^ k') ^ i * y := by
  have exponent : Fintype.card K ^ d = k * ((∑ i ∈ range d, Fintype.card K ^ i) * k') + 1 := by
    have := geom_sum_mul_add (Fintype.card K - 1) d
    rw [Nat.sub_add_cancel Fintype.one_lt_card.le, order] at this
    rw [← this]
    ring
  induction i with
  | zero => simp
  | succ i ih =>
    have same : ((normFrom K d z ^ k') ^ i * y) ^ k = z := by
      rw [mul_pow, pow_right_comm _ i, unity, one_pow, one_mul, root]
    rw [Nat.mul_succ, pow_add, pow_mul, ih, exponent, pow_succ, pow_mul _ k, same, pow_mul, pow_succ', mul_assoc]
    rfl

variable [Finite L]

/-- **Kummer extensions.** If that root of unity is primitive, then `y` has degree `k` over the extension that holds
`z`, and the norm of `s - y` down to it is `s ^ k - z`. -/
theorem InExtension.root (hz : InExtension K d z) (order : Fintype.card K - 1 = k' * k)
    (generates : IsPrimitiveRoot (normFrom K d z ^ k') k) (root : y ^ k = z) :
    InExtension K (d * k) y ∧
      ∀ s : K, normFrom K (d * k) (algebraMap K L s - y) = normFrom K d (algebraMap K L (s ^ k) - z) := by
  have large := Fintype.one_lt_card (α := K)
  have pos : 0 < k := Nat.pos_of_mul_pos_left (a := k') (by omega)
  have conjugate := conjugate_of_root order generates.pow_eq_one root
  have nonzero : y ≠ 0 := by
    have : Module.Finite K L := .of_finite
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_dvd_of_pos hz.dvd finrank_pos)
    have : 0 < k' := Nat.pos_of_mul_pos_right (b := k) (by omega)
    refine fun zero => generates.ne_zero pos.ne' ?_
    rw [← root, zero, zero_pow pos.ne', normFrom, sum_range_succ', zero_pow (by simp), zero_pow this.ne']
  refine ⟨⟨?_, by rw [conjugate, generates.pow_eq_one, one_mul]⟩, fun s => ?_⟩
  · obtain ⟨i, degree⟩ := hz.dvd
    have fixed := (FiniteField.forall_pow_card_pow_eq_self_iff K L _).2 dvd_rfl y
    rw [degree] at fixed ⊢
    rw [conjugate] at fixed
    exact mul_dvd_mul_left d ((generates.pow_eq_one_iff_dvd i).1 (mul_right_cancel₀ nonzero (by rwa [one_mul])))
  · simp only [normFrom_mul_degree, FiniteField.sub_pow_card_pow, conjugate, ← map_pow, FiniteField.pow_card_pow]
    rw [prod_sub_root_mul generates pos, root, map_pow]

/-- The norms of the shifts of `z` are the values of its minimal polynomial. -/
theorem inExtension_of_irreducible {g : K[X]} (irreducible : Irreducible g) (monic : g.Monic) (root : aeval z g = 0) :
    InExtension K g.natDegree z ∧ ∀ s, normFrom K g.natDegree (algebraMap K L s - z) = algebraMap K L (g.eval s) := by
  have fixed := FiniteField.pow_card_pow_eq_self_iff_of_aeval_eq_zero irreducible root
  refine ⟨⟨(fixed _).1 ((FiniteField.forall_pow_card_pow_eq_self_iff K L _).2 dvd_rfl z), (fixed _).2 dvd_rfl⟩,
    fun s => ?_⟩
  rw [← eval₂_at_apply, ← eval_map, FiniteField.map_eq_prod_X_sub_C_pow irreducible monic root, eval_prod, normFrom,
    ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [eval_sub, eval_X, eval_C, FiniteField.sub_pow_card_pow, ← map_pow, FiniteField.pow_card_pow]

/-- An irreducible cubic can have any nonzero values at 0 and 1. There are `|K|` cubics with these values, and each of
the other `|K| - 2` elements is a root of only one of them. -/
theorem exists_irreducible_cubic {a : K} (nonzero : a ≠ 0) :
    ∃ g : K[X], Irreducible g ∧ g.Monic ∧ g.natDegree = 3 ∧ g.eval 0 = a ∧ g.eval 1 = 1 := by
  obtain ⟨t, missed⟩ : ∃ t : K, ∀ s : K, (s ^ 3 - a * s + a) / (s - s ^ 2) ≠ t := by
    by_contra! onto
    exact zero_ne_one (α := K) (Finite.injective_iff_surjective.2 onto (by simp))
  obtain ⟨g, monic, degree, value⟩ : ∃ g : K[X], g.Monic ∧ g.natDegree = 3 ∧
      ∀ s, g.eval s = s ^ 3 - a * s + a - t * (s - s ^ 2) :=
    ⟨X ^ 3 + C t * X ^ 2 + C (-a - t) * X + C a, by monicity!, by compute_degree!,
      fun s => by simp; ring⟩
  have rootless (s : K) (zero : g.eval s = 0) : False := by
    rw [value] at zero
    have h₀ : s ≠ 0 := by rintro rfl; simp [nonzero] at zero
    have h₁ : 1 - s ≠ 0 := sub_ne_zero.2 (by rintro rfl; simp at zero)
    exact missed s (div_eq_of_eq_mul (by convert mul_ne_zero h₀ h₁ using 1; ring) (sub_eq_zero.1 zero))
  exact ⟨g, irreducible_of_degree_le_three_of_not_isRoot (by simp [degree]) rootless, monic, degree,
    by simp [value], by simp [value]⟩

end RigidMatrices.Curve
