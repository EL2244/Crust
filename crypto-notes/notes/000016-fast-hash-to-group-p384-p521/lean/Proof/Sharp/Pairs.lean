import Proof.Sharp.Radicand
import Proof.Sharp.PairsCount
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! # The fourth-root map: the curve of pairs with equal abscissa

Where s is not a square the abscissa is B c / 2, and y = z + 1/z + 4 is a root of
y^4 - 8 y^3 - K (y - 4)^2 - c (y - 6) y^2. Unordered pairs of roots y, y' lie on the cubic curve w^2 = f(x),
with x = 8 K (y - 6) (y' - 6) / (y y')^2, and ordered pairs on a double cover v^2 = h(x, w) of it. -/
namespace HashToGroup.Proof
open NistP Finset Stepanov
open Polynomial hiding C
open scoped Classical

local notation "PC" => Polynomial.C

variable {C : Curve}

namespace ConstsFourth
variable (k : ConstsFourth C)

/-- Up to a constant, g(B c / 2) is c^3 + 4 K c - 32 K. -/
theorem cubic_ne_zero (c : C.F) : c ^ 3 + 4 * k.K * c - 32 * k.K ≠ 0 := fun e =>
  g_ne_zero (k.B * c / 2) (by
    have := C.two_ne_zero'
    rw [g, ← k.B_eq]
    rw [k.K_eq] at e
    field_simp
    linear_combination k.B ^ 3 * e + k.B * (12 * c - 96) * (k.B * k.Binv + 1) * k.Binv_eq)

namespace Pairs

/-- The cubic. -/
noncomputable def f : C.F[X] := 2 * PC k.K * X * (X ^ 2 + 12 * X - (PC k.K + 108))

/-- A polynomial in x as a function on the curve. -/
noncomputable abbrev ι (a : C.F[X]) : Fn (f k) := ⟨a, 0⟩

/-- The denominator of y + y'. -/
noncomputable def d : C.F[X] := X * (X + 18) ^ 2

/-- A factor of the norm of prod. -/
noncomputable def ε : C.F[X] := PC k.K + 108 - 18 * X

/-- The function d (y + y'). -/
noncomputable def sum : Fn (f k) := ⟨X * (144 * X + 2592 - PC k.K * (X + 6)), -4 * (X + 9)⟩

/-- The function -x (x + 18) y y' / 4. -/
noncomputable def prod : Fn (f k) := ⟨PC k.K * X, 3⟩

/-- The function 4 K ε / (y y'). -/
noncomputable def inv : Fn (f k) := ⟨-PC k.K * X, 3⟩

/-- The function (d (y - y'))^2. -/
noncomputable def h : Fn (f k) := sum k ^ 2 + ι k (16 * d * (X + 18)) * prod k

/-- The function 4 d^2 (y - 6) (y - 2) on the double cover, where v = d (y - y'). -/
noncomputable def u : Ext (h k) :=
  ⟨sum k ^ 2 + h k - ι k (16 * d) * sum k + ι k (48 * d ^ 2), 2 * sum k - ι k (16 * d)⟩

/-- The function K d ε^2 c. -/
noncomputable def c : Fn (f k) :=
  ι k (PC k.K * ε k ^ 2) * (sum k - ι k (8 * d)) - ι k (2 * PC k.K * d * ε k) * inv k + sum k * inv k ^ 2

/-! The factors in the three identities below. -/

noncomputable def h1 : Fn (f k) := ⟨24 * X ^ 2 + (PC k.K + 432) * X - 18 * PC k.K, 6⟩

noncomputable def h2 : Fn (f k) :=
  ⟨PC k.K * X ^ 2 + (22 * PC k.K + 864) * X + 144 * (PC k.K + 108), 2 * (X + 12)⟩

noncomputable def h3 : Fn (f k) :=
  ⟨X * (144 * X ^ 2 - (22 * PC k.K + 864) * X + PC k.K * (PC k.K + 108)), 2 * (12 * X - (PC k.K + 108))⟩

noncomputable def h4 : Fn (f k) :=
  ⟨X * (2 * X ^ 2 - (PC k.K + 72) * X - 30 * PC k.K - 1944), -2 * (X + 36)⟩

noncomputable def m : Fn (f k) :=
  ⟨4 * X * (3 * PC k.K * X ^ 4 + 144 * (PC k.K + 108) * X ^ 3 - 2 * (PC k.K - 864) * (PC k.K + 108) * X ^ 2
      - 144 * (PC k.K + 108) ^ 2 * X + 3 * PC k.K * (PC k.K + 108) ^ 2),
    -(X ^ 2 + (PC k.K + 108)) * (18 * X ^ 2 + (PC k.K + 1080) * X - 18 * (PC k.K + 108))⟩

/-- Up to squares, the product of (y - 6) (y - 2) and (y' - 6) (y' - 2). -/
noncomputable def φ : Fn (f k) := ι k (PC k.K) * h4 k

/-- Up to squares, the cubic g at the abscissa. -/
noncomputable def ψ : Fn (f k) := ι k (PC k.B * X) * (h2 k * h3 k)

/-! ## Three identities -/

open QuadraticAlgebra in
/-- Splits an equation between functions into two equations between polynomials. -/
local macro "split_fn" : tactic => `(tactic| (ext1 <;> simp only [pow_two, pow_three, re_mul, im_mul, re_add,
  im_add, re_sub, im_sub, re_ofNat, im_ofNat]))

theorem h_eq : h k = ι k X * (h1 k * h2 k) := by
  rw [h]
  split_fn <;> simp only [sum, prod, d, h1, h2, f] <;> ring

theorem norm_u : ι k (PC k.K) * (u k).norm = (ι k (8 * d) * prod k) ^ 2 * h4 k := by
  rw [norm_eq]
  simp only [u, h_eq]
  split_fn <;> simp only [sum, prod, d, h1, h2, h4, f] <;> ring

private theorem c_eq : c k = ι k (PC k.K) * ⟨X * (-6 * PC k.K * X ^ 4
      + ((PC k.K + 108) ^ 2 - 504 * (PC k.K + 108) + 104976) * X ^ 3
      + 16 * (4 * (PC k.K + 108) ^ 2 - 729 * (PC k.K + 108) + 78732) * X ^ 2
      - (PC k.K + 108) * ((PC k.K + 108) ^ 2 - 504 * (PC k.K + 108) + 104976) * X
      - 6 * PC k.K * (PC k.K + 108) ^ 2),
    4 * (X ^ 2 + (PC k.K + 108)) * (9 * X ^ 2 - (PC k.K + 108) * X - 9 * (PC k.K + 108))⟩ := by
  rw [c]
  split_fn <;> simp only [sum, inv, d, ε, f] <;> ring

theorem cubic_c : 2 * (c k ^ 3 + ι k (4 * PC k.K * (PC k.K * d * ε k ^ 2) ^ 2) * c k
    - ι k (32 * PC k.K * (PC k.K * d * ε k ^ 2) ^ 3)) = ι k (PC k.K ^ 3) * (h2 k * h3 k) * m k ^ 2 := by
  rw [c_eq]
  split_fn <;> simp only [h2, h3, m, d, ε, f] <;> ring

/-! ## Norms -/

/-! The norms of h1 to h4 without their square factors and the factor x. -/

noncomputable def n1 : C.F[X] := 576 * X ^ 2 - 24 * PC k.K * X + PC k.K ^ 2
noncomputable def n2 : C.F[X] := (PC k.K * (X + 8) + 864) ^ 2 - 8 * PC k.K * X ^ 3
noncomputable def n3 : C.F[X] := X * (8 * X - PC k.K) ^ 2 + 8 * PC k.K * (PC k.K + 108)
noncomputable def n4 : C.F[X] :=
  4 * X ^ 3 - (12 * PC k.K + 432) * X ^ 2 + (PC k.K - 108) ^ 2 * X + 32 * PC k.K * (PC k.K + 108)

theorem norm_ι (a : C.F[X]) : (ι k a).norm = a ^ 2 := by simp [norm_eq]

theorem norm_h1 : (h1 k).norm = n1 k * (X + 18) ^ 2 := by
  rw [norm_eq]; simp only [h1, n1, f]; ring
theorem norm_h2 : (h2 k).norm = n2 k * (X + 18) ^ 2 := by
  rw [norm_eq]; simp only [h2, n2, f]; ring
theorem norm_h3 : (h3 k).norm = X * n3 k * ε k ^ 2 := by
  rw [norm_eq]; simp only [h3, n3, ε, f]; ring
theorem norm_h4 : (h4 k).norm = X * n4 k * (X + 18) ^ 2 := by
  rw [norm_eq]; simp only [h4, n4, f]; ring
theorem norm_prod : (prod k).norm = PC k.K * X * (X + 18) * ε k := by
  rw [norm_eq]; simp only [prod, ε, f]; ring

theorem norm_h : (h k).norm = n1 k * n2 k * (X * (X + 18) ^ 2) ^ 2 := by
  rw [h_eq, map_mul, map_mul, norm_ι, norm_h1, norm_h2]; ring

theorem norm_φ : (φ k).norm = X * n4 k * (PC k.K * (X + 18)) ^ 2 := by
  rw [φ, map_mul, norm_ι, norm_h4]; ring

theorem norm_ψ : (ψ k).norm = X * (n2 k * n3 k) * (PC k.B * X * (X + 18) * ε k) ^ 2 := by
  rw [ψ, map_mul, map_mul, norm_ι, norm_h2, norm_h3]; ring

theorem norm_norm_u : (u k).norm.norm = X * n4 k * (64 * X ^ 3 * (X + 18) ^ 6 * ε k) ^ 2 := by
  have e := congrArg QuadraticAlgebra.norm (norm_u k)
  rw [map_mul, map_mul, map_pow, map_mul, norm_ι, norm_ι, norm_h4, norm_prod, d] at e
  apply mul_left_cancel₀ (pow_ne_zero 2 (C_ne_zero.2 k.K_ne_zero))
  rw [e]
  ring

/-! ## None of the norms is a constant times a square -/

private theorem two_pow_ne (n : ℕ) : ((2 ^ n : ℕ) : C.F) ≠ 0 := by
  exact_mod_cast pow_ne_zero n C.two_ne_zero'

theorem natDegree_f : (f k).natDegree = 3 := by
  unfold f
  compute_degree!
  exact ⟨C.two_ne_zero', k.K_ne_zero⟩

theorem odd_f : Odd (f k).natDegree := by rw [natDegree_f]; decide

private theorem deg_n1 : (n1 k).natDegree = 2 := by
  have := mul_ne_zero (pow_ne_zero 6 C.two_ne_zero') (pow_ne_zero 2 C.three_ne_zero')
  unfold n1
  compute_degree!
  norm_num at this
  exact this

private theorem deg_n2 : (n2 k).natDegree = 3 := by
  unfold n2
  compute_degree!
  exact ⟨two_pow_ne 3, k.K_ne_zero⟩

private theorem deg_n3 : (n3 k).natDegree = 3 := by
  unfold n3
  compute_degree!
  exact two_pow_ne 6

private theorem deg_n4 : (n4 k).natDegree = 3 := by
  unfold n4
  compute_degree!
  exact two_pow_ne 2

private theorem n1_zero : (n1 k).eval 0 ≠ 0 := by simpa [n1] using k.K_ne_zero

private theorem n2_zero : (n2 k).eval 0 ≠ 0 := fun e =>
  pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 3 C.two_ne_zero') k.K_add_108_ne_zero) (by
    simp only [n2, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat] at e
    linear_combination e)

private theorem n4_zero : (n4 k).eval 0 ≠ 0 := by
  simpa [n4, k.K_ne_zero, k.K_add_108_ne_zero] using two_pow_ne (C := C) 5

/-- A root of n3 would give a root of the cubic g. -/
private theorem n3_ne_zero (x : C.F) : (n3 k).eval x ≠ 0 := fun e => by
  have h : k.K + 216 ≠ 0 := fun h => k.cubic_ne_zero 24 (by linear_combination 64 * h)
  refine k.cubic_ne_zero (-2 * (8 * x ^ 2 + 144 * x - k.K * x - 12 * k.K) / (k.K + 216)) ?_
  simp only [n3, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat] at e
  field_simp
  linear_combination -8 * (8 * x ^ 3 + (432 - k.K) * x ^ 2 + (7776 - 36 * k.K) * x
    + 46656 - 432 * k.K - k.K ^ 2) * e

private theorem isCoprime_n3 {q : C.F[X]} (h0 : q.eval 0 ≠ 0) (hq : q.natDegree ≤ 2) : IsCoprime (n3 k) q := by
  have hi : Irreducible (n3 k) :=
    (irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [deg_n3]; norm_num) (deg_n3 k).le).2
      (Multiset.eq_zero_of_forall_notMem fun x hx => n3_ne_zero k x (isRoot_of_mem_roots hx))
  refine hi.coprime_iff_not_dvd.2 fun hd => ?_
  have := natDegree_le_of_dvd hd fun e => h0 (by simp [e])
  rw [deg_n3] at this
  omega

private theorem isCoprime_n3_n4 : IsCoprime (n3 k) (n4 k) := by
  have h7 : (7 : C.F) ≠ 0 := fun e => by
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 7 C.p).1 (by exact_mod_cast e))
    have := k.p_mod
    omega
  have h := isCoprime_n3 k (q := (-176 * PC k.K - 6912) * X ^ 2 + (16 * (PC k.K - 108) ^ 2 - PC k.K ^ 2) * X
      + 504 * PC k.K * (PC k.K + 108)) (fun e => mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero 3 C.two_ne_zero') (pow_ne_zero 2 C.three_ne_zero')) h7) k.K_ne_zero) k.K_add_108_ne_zero (by
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_neg, eval_X, eval_C, eval_ofNat] at e
      linear_combination e)) (by compute_degree)
  exact isCoprime_of_combination one_ne_zero h (U := -1) (V := 16) (by simp only [n3, n4, map_one]; ring)

private theorem ne_zero_of_eval {q : C.F[X]} (h : q.eval 0 ≠ 0) : q ≠ 0 := fun e => h (by simp [e])

private theorem X18 : (X + 18 : C.F[X]) ≠ 0 := X_add_C_ne_zero 18

private theorem ε_ne : ε k ≠ 0 := ne_zero_of_eval (by simpa [ε] using k.K_add_108_ne_zero)

theorem natDegree_norm_h : (h k).norm.natDegree = 11 := by
  have e : (X + 18 : C.F[X]).natDegree = 1 := natDegree_X_add_C 18
  have h1 := ne_zero_of_eval (n1_zero k)
  have h2 := ne_zero_of_eval (n2_zero k)
  rw [norm_h, natDegree_mul (mul_ne_zero h1 h2) (pow_ne_zero _ (mul_ne_zero X_ne_zero (pow_ne_zero _ X18))),
    natDegree_mul h1 h2, natDegree_pow, natDegree_mul X_ne_zero (pow_ne_zero _ X18), natDegree_pow, deg_n1,
    deg_n2, natDegree_X, e]

private theorem notSq {q a g : C.F[X]} (e : q = g * a ^ 2) (ha : a ≠ 0) (hg : ¬IsConstSq g) : ¬IsConstSq q :=
  fun h => hg (IsConstSq.of_mul_sq ha (e ▸ h))

/-- The three functions take nonzero square values together at no more than about an eighth of the ordered pairs. -/
theorem card_le : 8 * (#{c : TowerPt (h k) | quadraticChar C.F (c.eval (u k)) = 1 ∧
      quadraticChar C.F (c.1.1.eval (φ k)) = 1 ∧ quadraticChar C.F (c.1.1.eval (ψ k)) = 1} : ℝ)
    ≤ C.p + 8272 * √(C.p : ℝ) := by
  have hK := C_ne_zero.2 k.K_ne_zero
  have hB := C_ne_zero.2 k.B_ne_zero
  have a1 := n1_zero k
  have a2 := n2_zero k
  have a3 := n3_ne_zero k 0
  have a4 := n4_zero k
  have b2 := ne_zero_of_eval a2
  have s1 := mul_ne_zero hK X18
  have s2 := mul_ne_zero (mul_ne_zero (mul_ne_zero hB X_ne_zero) X18) (ε_ne k)
  have s3 := mul_ne_zero X_ne_zero (pow_ne_zero 2 (X18 (C := C)))
  have c64 : (64 : C.F[X]) ≠ 0 := C_ne_zero.2 (two_pow_ne 6)
  have := card_tower_sq_le p_ne_two (odd_f k) (by rw [natDegree_norm_h]; decide) (e := 24) (d := 6) (d' := 13)
    (notSq (norm_norm_u k) (mul_ne_zero (mul_ne_zero (mul_ne_zero c64 (pow_ne_zero _ X_ne_zero))
      (pow_ne_zero _ X18)) (ε_ne k)) (not_isConstSq_X_mul a4))
    (notSq (norm_φ k) s1 (not_isConstSq_X_mul a4))
    (notSq (norm_ψ k) s2 (not_isConstSq_X_mul (by rw [eval_mul]; exact mul_ne_zero a2 a3)))
    (notSq (g := n2 k * n3 k * n4 k) (by rw [map_mul, norm_φ, norm_ψ]; ring)
      (mul_ne_zero (mul_ne_zero X_ne_zero s1) s2) (not_isConstSq_of_odd (by
        rw [natDegree_mul (mul_ne_zero b2 (ne_zero_of_eval a3)) (ne_zero_of_eval a4),
          natDegree_mul b2 (ne_zero_of_eval a3), deg_n2, deg_n3, deg_n4]
        decide)))
    (notSq (g := X * (n1 k * n2 k * n4 k)) (by rw [map_mul, norm_h, norm_φ]; ring) (mul_ne_zero s3 s1)
      (not_isConstSq_X_mul (by rw [eval_mul, eval_mul]; exact mul_ne_zero (mul_ne_zero a1 a2) a4)))
    (notSq (g := X * (n1 k * n3 k)) (by rw [map_mul, norm_h, norm_ψ]; ring)
      (mul_ne_zero (mul_ne_zero b2 s3) s2)
      (not_isConstSq_X_mul (by rw [eval_mul]; exact mul_ne_zero a1 a3)))
    (notSq (g := n3 k * (n1 k * n4 k)) (by rw [map_mul, map_mul, norm_h, norm_φ, norm_ψ]; ring)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero X_ne_zero b2) s3) s1) s2)
      fun e => not_isConstSq_of_odd (by rw [deg_n3]; decide) (e.of_isCoprime
        ((isCoprime_n3 k a1 (deg_n1 k).le).mul_right (isCoprime_n3_n4 k))))
    (by rw [norm_norm_u, n4, ε]; compute_degree) (by rw [norm_φ, n4]; compute_degree)
    (by rw [norm_ψ, n2, n3, ε]; compute_degree)
  rw [natDegree_norm_h, natDegree_f] at this
  norm_num at this
  exact this

/-- The pairs that the count leaves aside have x among the zeros of this polynomial. -/
noncomputable def side : C.F[X] := (X ^ 2 + 12 * X - (PC k.K + 108)) * (X + 18) * ε k * n4 k

theorem side_ne_zero : side k ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_zero_of_eval (by simpa using neg_ne_zero.2 k.K_add_108_ne_zero))
    X18) (ε_ne k)) (ne_zero_of_eval (n4_zero k))

end Pairs
end ConstsFourth
end HashToGroup.Proof
