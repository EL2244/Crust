import Shared.Algebra.Fields.Cyclotomic
import Shared.Algebra.Polynomial.Lagrange
import Shared.LinearAlgebra.Logb
import Shared.Probability.Uniform

/-!
# Hashing by evaluating a polynomial

The bits of a string are read as the coefficients of a polynomial, which is evaluated at a random element of a field of
characteristic 2. This hash function is linear and almost universal. The field is `F₂[T] / (T^(2u) + T^u + 1)` for a
power `u` of 3, so that no search is needed to find it, and its arithmetic is written out on strings of bits.
-/

noncomputable section

open Finset Polynomial

namespace PolynomialHash

variable {t n : ℕ}

/-- The least power of 3 that is at least `t`. -/
def half (t : ℕ) : ℕ := 3 ^ Nat.clog 3 t

/-- The number of bits of a key and of a hash value. It is between `2 t` and `6 t`. -/
def width (t : ℕ) : ℕ := 2 * half t

theorem half_pos (t : ℕ) : 0 < half t := Nat.pow_pos (by norm_num)

theorem le_width (t : ℕ) : 2 * t ≤ width t := Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by norm_num) t)

theorem half_lt (ht : 0 < t) : half t < 3 * t := Nat.pow_clog_lt_mul (by norm_num) ht

theorem width_le (ht : 0 < t) : width t ≤ 6 * t := by
  have := half_lt ht
  rw [width]
  omega

/-- An element of the field, as the list of its coefficients. -/
abbrev Word (t : ℕ) : Type := Fin (width t) → ZMod 2

/-- The element `T ^ k`, for `k` below the width. -/
def power (t k : ℕ) : Word t := fun i => if i.val = k then 1 else 0

/-- Multiplication by `T`: shift the coefficients, and replace `T ^ (2 u)` by `T ^ u + 1`. -/
def shift (v : Word t) : Word t := fun i =>
  (Fin.cons 0 v : Fin (width t + 1) → ZMod 2) i.castSucc +
    (Fin.cons 0 v : Fin (width t + 1) → ZMod 2) (Fin.last _) * (power t (half t) i + power t 0 i)

/-- Multiplication in the field. -/
def mul (a v : Word t) : Word t := fun i => ∑ j, a j * (shift^[j.val] v) i

end PolynomialHash

open PolynomialHash in
/-- The value at `key` of the polynomial with the coefficients `x`. -/
def polynomialHash {t n : ℕ} (key : Word t) (x : Fin n → ZMod 2) : Word t :=
  fun i => ∑ j, x j * ((mul key)^[j.val] (power t 0)) i

namespace PolynomialHash

variable {t n : ℕ} {K : Type} [Field K] (ι : ZMod 2 →+* K) {θ : K}

/-- The value at `θ` of the polynomial with the coefficients `x`. -/
def value (θ : K) (x : Fin n → ZMod 2) : K := ∑ i, ι (x i) * θ ^ i.val

theorem value_sub (x x' : Fin n → ZMod 2) : value ι θ (x - x') = value ι θ x - value ι θ x' := by
  simp only [value, Pi.sub_apply, map_sub, sub_mul, sum_sub_distrib]

/-- The trinomial is irreducible, so it has a root in a field whose elements the words stand for. -/
theorem exists_field (t : ℕ) : ∃ (K : Type) (_ : Field K) (ι : ZMod 2 →+* K) (θ : K),
    θ ^ width t = θ ^ half t + 1 ∧ Function.Injective (value ι θ : Word t → K) := by
  obtain ⟨f, hf⟩ : ∃ f : (ZMod 2)[X], f = X ^ width t + X ^ half t + 1 := ⟨_, rfl⟩
  have irreducible : Fact (Irreducible f) := ⟨hf ▸ irreducible_trinomial_two _⟩
  have degree : f.natDegree = width t := hf ▸ natDegree_trinomial (half_pos t)
  refine ⟨AdjoinRoot f, inferInstance, AdjoinRoot.of f, AdjoinRoot.root f, ?_, fun v v' h => ?_⟩
  · have root : AdjoinRoot.mk f (X ^ width t + X ^ half t + 1) = 0 := by rw [← hf, AdjoinRoot.mk_self]
    have two : AdjoinRoot.of f (1 + 1) = 0 := by rw [show (1 + 1 : ZMod 2) = 0 by decide, map_zero]
    simp only [map_add, map_pow, map_one, AdjoinRoot.mk_X] at root two
    linear_combination root - (AdjoinRoot.root f ^ half t + 1) * two
  · let p := (degreeLTEquiv (ZMod 2) (width t)).symm (v - v')
    have dvd : f ∣ p.1 := AdjoinRoot.mk_eq_zero.1 <| by
      rw [degreeLTEquiv_symm_apply, map_sum]
      simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
      exact (value_sub _ v v').trans (sub_eq_zero.2 h)
    have zero : p.1 = 0 := by
      by_contra ne
      exact (natDegree_lt_of_mem_degreeLT p.2 ne).not_ge (degree.ge.trans (natDegree_le_of_dvd dvd ne))
    refine sub_eq_zero.1 (funext fun i => ?_)
    rw [← (degreeLTEquiv (ZMod 2) (width t)).apply_symm_apply (v - v'), degreeLTEquiv_apply]
    exact (congrArg (coeff · i) zero).trans (by simp)

theorem value_power {k : ℕ} (hk : k < width t) : value ι θ (power t k) = θ ^ k := by
  rw [value, sum_eq_single ⟨k, hk⟩ (fun i _ h => by simp [power, show i.val ≠ k from fun e => h (Fin.ext e)]) (by simp)]
  simp [power]

theorem value_shift (hθ : θ ^ width t = θ ^ half t + 1) (v : Word t) : value ι θ (shift v) = θ * value ι θ v := by
  have pos := half_pos t
  have top : θ ^ width t = value ι θ (power t (half t)) + value ι θ (power t 0) := by
    rw [value_power ι (by rw [width]; omega), value_power ι (by rw [width]; omega), hθ, pow_zero]
  have longer : value ι θ (Fin.cons 0 v : Fin (width t + 1) → ZMod 2) = θ * value ι θ v := by
    simp [value, Fin.sum_univ_succ, mul_sum, pow_succ', mul_left_comm]
  rw [← longer, value, value, Fin.sum_univ_castSucc, Fin.val_last, top, value, value, ← sum_add_distrib, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [shift, map_add, map_mul, Fin.val_castSucc]
  ring

/-- If `f` multiplies by `η`, then a combination of its iterates multiplies by a polynomial in `η`. -/
theorem value_combination {f : Word t → Word t} {η : K} (hf : ∀ v, value ι θ (f v) = η * value ι θ v)
    (x : Fin n → ZMod 2) (v : Word t) :
    (value ι θ fun i => ∑ j, x j * (f^[j.val] v) i) = value ι η x * value ι θ v := by
  have iterate (j : ℕ) : value ι θ (f^[j] v) = η ^ j * value ι θ v := by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', hf, ih, pow_succ', mul_assoc]
  calc _ = ∑ j, ι (x j) * value ι θ (f^[j.val] v) := by
        simp only [value, map_sum, map_mul, sum_mul, mul_sum, mul_assoc]
        exact sum_comm
    _ = _ := by simp only [iterate, ← mul_assoc, ← sum_mul]; rfl

theorem value_hash (hθ : θ ^ width t = θ ^ half t + 1) (key : Word t) (x : Fin n → ZMod 2) :
    value ι θ (polynomialHash key x) = value ι (value ι θ key) x :=
  (value_combination ι (f := mul key) (value_combination ι (value_shift ι hθ) key) x _).trans <| by
    rw [value_power ι (Nat.mul_pos two_pos (half_pos t)), pow_zero, mul_one]

end PolynomialHash

open PolynomialHash

variable {t n : ℕ}

theorem polynomialHash_add (key : Word t) (x x' : Fin n → ZMod 2) :
    polynomialHash key (x + x') = polynomialHash key x + polynomialHash key x' :=
  funext fun i => by simp only [polynomialHash, Pi.add_apply, add_mul, sum_add_distrib]

/-- Two strings collide only if the key is one of the at most `n` roots of their difference. -/
theorem pr_polynomialHash_eq_le {x x' : Fin n → ZMod 2} (ne : x ≠ x') :
    ((unif (Word t)).pr fun key => polynomialHash key x = polynomialHash key x') ≤ n * 2⁻¹ ^ (2 * t) := by
  classical
  obtain ⟨K, _, ι, θ, hθ, injective⟩ := exists_field t
  let p := (degreeLTEquiv K n).symm fun i => ι (x i) - ι (x' i)
  have nonzero : p.1 ≠ 0 := fun h => ne <| funext fun i => ι.injective <| sub_eq_zero.1 <| by
    rw [← congrFun ((degreeLTEquiv K n).apply_symm_apply fun i => ι (x i) - ι (x' i)) i, degreeLTEquiv_apply]
    exact (congrArg (coeff · i) h).trans (by simp)
  have few : #{key : Word t | polynomialHash key x = polynomialHash key x'} ≤ n := by
    refine le_trans (card_le_card fun key h => mem_filter.2 ⟨mem_univ key, ?_⟩)
      ((card_filter_eval_comp_eq_zero_le nonzero injective.injOn).trans (natDegree_lt_of_mem_degreeLT p.2 nonzero).le)
    have same := congrArg (value ι θ) (mem_filter.1 h).2
    rw [value_hash ι hθ, value_hash ι hθ] at same
    rw [eval_degreeLTEquiv_symm]
    simp only [sub_mul, sum_sub_distrib]
    exact sub_eq_zero.2 same
  have many : (2 : ℝ) ^ (2 * t) ≤ Fintype.card (Word t) := by
    simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) (le_width t)
  rw [pr_unif, inv_pow, ← div_eq_mul_inv]
  exact div_le_div₀ n.cast_nonneg (by exact_mod_cast few) (by positivity) many
