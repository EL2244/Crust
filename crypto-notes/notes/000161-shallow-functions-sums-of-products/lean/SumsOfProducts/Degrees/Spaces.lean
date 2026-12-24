import Shared.Algebra.SubmoduleProduct

/-!
# Polynomials in a vector (Section 13)

Here `k` is a field and `R` a commutative algebra over it. A vector is a tuple `v` of elements of `R`. The polynomials
of degree at most `e` in it form the space `aff k v ^ e`, and all the polynomials in it form the space `alg k v`. Spaces
are added and multiplied like numbers, so a statement about degrees is an inequality in an ordered semiring.
-/

noncomputable section

namespace SumsOfProducts.Degrees

variable {k R ι : Type} [Field k] [CommRing R] [Algebra k R] {X Y Z H : Submodule k R} {𝔄 : Subalgebra k R} {v : ι → R}

/-! ## Sums of spaces -/

/-- The binomial theorem for spaces. -/
theorem mul_add_pow_le {n : ℕ} (h : ∀ i j, i + j = n → Z * X ^ i * Y ^ j ≤ H) : Z * (X + Y) ^ n ≤ H := by
  induction n generalizing Z with
  | zero => simpa only [pow_zero, mul_one] using h 0 0 rfl
  | succ n ih =>
    rw [pow_succ', ← mul_assoc, mul_add, add_mul]
    exact add_le (ih fun i j e => le_of_eq_of_le (by ring) (h (i + 1) j (by omega)))
      (ih fun i j e => le_of_eq_of_le (by ring) (h i (j + 1) (by omega)))

/-- If `X` can be traded for `Y` in the presence of `Z`, then this can be done again and again. -/
theorem mul_pow_le_mul_pow (h : Z * X ≤ Z * Y) (n : ℕ) : Z * X ^ n ≤ Z * Y ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]
  | succ n ih =>
    calc Z * X ^ (n + 1) = Z * X ^ n * X := by ring
      _ ≤ Z * Y ^ n * X := mul_le_mul_left ih X
      _ = Z * X * Y ^ n := by ring
      _ ≤ Z * Y * Y ^ n := mul_le_mul_left h _
      _ = Z * Y ^ (n + 1) := by ring

/-! ## Spaces within a subalgebra -/

theorem one_le_subalgebra : 1 ≤ 𝔄.toSubmodule := Submodule.one_le.2 𝔄.one_mem

theorem mul_le_subalgebra (hX : X ≤ 𝔄.toSubmodule) (hY : Y ≤ 𝔄.toSubmodule) : X * Y ≤ 𝔄.toSubmodule :=
  Submodule.mul_le.2 fun _ hx _ hy => 𝔄.mul_mem (hX hx) (hY hy)

theorem pow_le_subalgebra {n : ℕ} (hX : X ≤ 𝔄.toSubmodule) : X ^ n ≤ 𝔄.toSubmodule := by
  induction n with
  | zero => rw [pow_zero]; exact one_le_subalgebra
  | succ n ih => rw [pow_succ]; exact mul_le_subalgebra ih hX

theorem prod_le_subalgebra {s : Finset ι} {U : ι → Submodule k R} (h : ∀ i ∈ s, U i ≤ 𝔄.toSubmodule) :
    ∏ i ∈ s, U i ≤ 𝔄.toSubmodule :=
  Finset.prod_induction U (· ≤ 𝔄.toSubmodule) (fun _ _ => mul_le_subalgebra) one_le_subalgebra h

/-- Coefficients in a subalgebra stay there when polynomials are multiplied. -/
theorem mul_pow_le_subalgebra_mul {n : ℕ} (hZ : Z ≤ 𝔄.toSubmodule) (hX : X ≤ 𝔄.toSubmodule * Y) :
    Z * X ^ n ≤ 𝔄.toSubmodule * Y ^ n := by
  refine (mul_le_mul_right (pow_le_pow_left' hX n) Z).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_left (mul_le_subalgebra hZ (pow_le_subalgebra le_rfl)) _

/-! ## The spaces of a vector -/

variable (k) in
/-- The span of 1 and the entries of `v`. -/
def aff (v : ι → R) : Submodule k R := Submodule.span k (insert 1 (Set.range v))

theorem one_mem_aff : 1 ∈ aff k v := Submodule.subset_span (Set.mem_insert _ _)

theorem one_le_aff : 1 ≤ aff k v := Submodule.one_le.2 one_mem_aff

theorem mem_aff (v : ι → R) (i : ι) : v i ∈ aff k v := Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

theorem aff_le (one : 1 ≤ H) (entries : ∀ i, v i ∈ H) : aff k v ≤ H :=
  Submodule.span_le.2 (Set.insert_subset (Submodule.one_le.1 one) (Set.range_subset_iff.2 entries))

theorem aff_le_subalgebra (entries : ∀ i, v i ∈ 𝔄) : aff k v ≤ 𝔄.toSubmodule := aff_le one_le_subalgebra entries

theorem one_le_aff_pow {e : ℕ} : 1 ≤ aff k v ^ e := one_le_pow_of_one_le' one_le_aff e

theorem aff_pow_mono {e e' : ℕ} (h : e ≤ e') : aff k v ^ e ≤ aff k v ^ e' := pow_le_pow_right' one_le_aff h

variable (k) in
/-- The algebra that the entries of `v` generate, as a space. -/
def alg (v : ι → R) : Submodule k R := (Algebra.adjoin k (Set.range v)).toSubmodule

theorem mem_alg (v : ι → R) (i : ι) : v i ∈ alg k v := Algebra.subset_adjoin (R := k) (Set.mem_range_self i)

theorem one_le_alg : 1 ≤ alg k v := one_le_subalgebra

theorem alg_le_subalgebra (entries : ∀ i, v i ∈ 𝔄) : alg k v ≤ 𝔄.toSubmodule :=
  fun _ h => Algebra.adjoin_le (S := 𝔄) (Set.range_subset_iff.2 entries) h

/-- A polynomial in `V` idempotents has degree at most `V`. -/
theorem alg_le_aff_pow {V : ℕ} {w : Fin V → R} (hw : ∀ i, IsIdempotentElem (w i)) : alg k w ≤ aff k w ^ V := by
  rw [alg, Algebra.adjoin_eq_span, ← Fin.prod_const]
  refine Submodule.span_le.2 fun x hx => ?_
  obtain ⟨a, rfl⟩ := Submonoid.exists_of_mem_closure_range w x hx
  refine Submodule.prod_mem_prod fun i _ => ?_
  cases a i with
  | zero => rw [pow_zero]; exact one_mem_aff
  | succ n => rw [(hw i).pow_succ_eq]; exact mem_aff w i

end SumsOfProducts.Degrees
