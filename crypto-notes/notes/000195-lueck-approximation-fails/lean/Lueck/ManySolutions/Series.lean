import Lueck.ManySolutions.TwoVariables

/-!
# Lemma 5.2: one sheet of the surface

The paper expands one sheet of Lang's surface as the infinite product `W = ⋯ B₂ B₁ B₀`. Only its value modulo `x ^ P`
and `y ^ P` matters, where `P = q ^ k`, so here the product stops after `k` factors and is a matrix of polynomials. The
factor `u(-x ^ P)`, which disappears in the paper's limit, becomes a congruence modulo `x ^ P`. Rows and columns are
treated by one argument.
-/

noncomputable section

open Polynomial

namespace Lueck

/-- The product `B (k - 1) * ⋯ * B 1 * B 0`. -/
def descendingProduct {M : Type*} [Monoid M] (B : ℕ → M) : ℕ → M
  | 0 => 1
  | k + 1 => B k * descendingProduct B k

theorem descendingProduct_telescope {M : Type*} [Monoid M] {a a' : ℕ → M} (C : ℕ → M) (h : ∀ i, a i * a' i = 1)
    (h₀ : a' 0 * a 0 = 1) (k : ℕ) :
    descendingProduct (fun i => a' (i + 1) * C i * a i) k = a' k * descendingProduct C k * a 0 := by
  induction k with
  | zero => simp [descendingProduct, h₀]
  | succ k ih => simp only [descendingProduct, ih, ← mul_assoc]; rw [mul_assoc _ (a k), h, mul_one]

theorem map_descendingProduct {M M' H : Type*} [Monoid M] [Monoid M'] [FunLike H M M'] [MonoidHomClass H M M'] (f : H)
    (B : ℕ → M) (k : ℕ) : f (descendingProduct B k) = descendingProduct (fun i => f (B i)) k := by
  induction k <;> simp [descendingProduct, *]

/-- A family of matrices `t ↦ I + t ^ e E`, where `E² = 0` and `e` is a power of `p`. -/
structure Step (p : ℕ) (F n : Type) [Field F] [Fintype n] where
  E : Matrix n n F
  e : ℕ
  E_sq : E * E = 0
  e_eq_pow : ∃ i, e = p ^ i

namespace Step

variable {p : ℕ} {F n R R' : Type} [Field F] [Fintype n] [DecidableEq n]
  [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R']
  (u v : Step p F n)

/-- The matrix of a step of `t`, where `t` may lie in any algebra over `F`. -/
def eval (t : R) : Matrix n n R := 1 + t ^ u.e • u.E.map (algebraMap F R)

theorem map_eval (f : R →ₐ[F] R') (t : R) : f.mapMatrix (u.eval t) = u.eval (f t) := by
  rw [eval, eval, map_add, map_one]
  congr 1
  ext
  simp

theorem eval_zero [hp : Fact p.Prime] : u.eval (0 : R) = 1 := by
  obtain ⟨i, hi⟩ := u.e_eq_pow
  simp [eval, hi, hp.out.ne_zero]

theorem eval_add [Fact p.Prime] [CharP R p] (s t : R) : u.eval (s + t) = u.eval s * u.eval t := by
  obtain ⟨i, hi⟩ := u.e_eq_pow
  have square : u.E.map (algebraMap F R) * u.E.map (algebraMap F R) = 0 := by rw [← Matrix.map_mul, u.E_sq]; simp
  simp [eval, hi, add_pow_char_pow, add_mul, mul_add, add_smul, square, add_assoc]

variable [Fintype F]

local notation "q" => Fintype.card F

/-- The product `B (k - 1) ⋯ B 0`, where `B = u(x - x ^ q) v(y - y ^ q)` and `B i` is `B` with both variables raised to
the power `q ^ i`. -/
def W (k : ℕ) (x y : R) : Matrix n n R :=
  descendingProduct (fun i => u.eval (x ^ q ^ i - x ^ q ^ (i + 1)) * v.eval (y ^ q ^ i - y ^ q ^ (i + 1))) k

/-- The paper's `Cᵢ` if `s = 0`. With the two directions exchanged and `s = 1` it is `C'ᵢ`. -/
def conjugate (s : ℕ) (x y : R) (i : ℕ) : Matrix n n R :=
  u.eval (x ^ q ^ (i + s)) * v.eval (y ^ q ^ i - y ^ q ^ (i + 1)) * u.eval (-x ^ q ^ (i + s))

/-- The product `C (k - 1) ⋯ C 0 u(x)`. -/
def telescoped (s k : ℕ) (x y : R) : Matrix n n R := descendingProduct (conjugate u v s x y) k * u.eval x

theorem map_W (f : R →ₐ[F] R') (k : ℕ) (x y : R) : f.mapMatrix (W u v k x y) = W u v k (f x) (f y) := by
  simp only [W, map_descendingProduct, map_mul, map_eval, map_sub, map_pow]

theorem map_telescoped (f : R →ₐ[F] R') (s k : ℕ) (x y : R) :
    f.mapMatrix (telescoped u v s k x y) = telescoped u v s k (f x) (f y) := by
  unfold telescoped conjugate
  simp only [map_descendingProduct, map_mul, map_eval, map_sub, map_neg, map_pow]

variable [Fact p.Prime]

theorem W_zero (k : ℕ) : W u v k (0 : R) 0 = 1 := by
  simp only [W, zero_pow (pow_ne_zero _ Fintype.card_ne_zero), sub_zero, eval_zero, mul_one]
  induction k <;> simp [descendingProduct, *]

section

variable [CharP R p] (k : ℕ) (x y : R)

/-- The factors `u` telescope. -/
theorem telescope (s : ℕ) :
    descendingProduct (fun i => u.eval (-x ^ q ^ (i + 1)) * conjugate u v s x y i * u.eval (x ^ q ^ i)) k =
      u.eval (-x ^ q ^ k) * telescoped u v s k x y := by
  rw [descendingProduct_telescope (a := fun i => u.eval (x ^ q ^ i)) (a' := fun i => u.eval (-x ^ q ^ i))] <;>
    simp [telescoped, mul_assoc, ← eval_add, eval_zero]

theorem W_eq_row : W u v k x y = u.eval (-x ^ q ^ k) * telescoped u v 0 k x y := by
  rw [← telescope, W]
  congr 1
  funext i
  simp only [conjugate, add_zero, ← mul_assoc, ← eval_add]
  rw [mul_assoc _ _ (u.eval _), ← eval_add, neg_add_cancel, eval_zero, mul_one, neg_add_eq_sub]

theorem W_eq_column : W u v k x y = v.eval (-y ^ q ^ k) * telescoped v u 1 k y x := by
  rw [← telescope, W]
  congr 1
  funext i
  simp only [conjugate, ← mul_assoc, ← eval_add]
  rw [mul_assoc _ _ (v.eval _), ← eval_add, neg_add_cancel, eval_zero, one_mul, neg_add_eq_sub]

/-- As `t ^ q = t`, substituting `x + t` for `x` conjugates every `Cᵢ` by `u(t)`. -/
theorem telescoped_add (s : ℕ) (t : F) :
    telescoped u v s k (x + algebraMap F R t) y = u.eval (algebraMap F R t) * telescoped u v s k x y := by
  have frobenius (i : ℕ) : (x + algebraMap F R t) ^ q ^ i = algebraMap F R t + x ^ q ^ i := by
    rw [FiniteField.add_pow_card_pow, ← map_pow, FiniteField.pow_card_pow, add_comm]
  have conj : conjugate u v s (x + algebraMap F R t) y =
      fun i => u.eval (algebraMap F R t) * conjugate u v s x y i * u.eval (-algebraMap F R t) := by
    funext i
    simp only [conjugate, frobenius, neg_add_rev, eval_add, mul_assoc]
  rw [telescoped, conj,
    descendingProduct_telescope (a := fun _ => u.eval (-algebraMap F R t))
      (a' := fun _ => u.eval (algebraMap F R t))] <;>
    simp [telescoped, mul_assoc, ← eval_add, eval_zero]

end

open Plane

variable [CharP F p] {d s : ℕ}

omit [Fintype F] [Fact p.Prime] [CharP F p] in
theorem entriesLE_eval {D : ℕ} {Φ : F[X][X]} (h : WeightLE d D Φ) : EntriesLE d (u.e * D : ℕ) (u.eval Φ) :=
  (EntriesLE.one.mono (Int.natCast_nonneg _)).add (((h.pow u.e).smul (.const u.E)).mono (by simp))

/-- The monomials `xⁱ yʲ` of `C` have `i ≤ d j`: the power of `y` pays for the two factors `u`. -/
theorem entriesLE_conjugate (hd : 2 * u.e * q ^ s ≤ d * v.e) (i : ℕ) :
    EntriesLE d 0 (conjugate u v s (x : F[X][X]) y i) := by
  have along : WeightLE d (q ^ (i + s) : ℕ) (x ^ q ^ (i + s) : F[X][X]) := (WeightLE.x.pow _).mono (mul_one _).le
  have across : WeightLE d ((q ^ i : ℕ) * -d) (y ^ q ^ i - y ^ q ^ (i + 1) : F[X][X]) :=
    (WeightLE.y.pow _).sub <| (WeightLE.y.pow _).mono <|
      Int.mul_le_mul_of_nonpos_right (mod_cast Nat.pow_le_pow_right Fintype.card_pos i.le_succ) (by omega)
  rw [conjugate, eval.eq_1 v, mul_add, add_mul, mul_one, ← eval_add, add_neg_cancel, eval_zero,
    Matrix.mul_smul, Matrix.smul_mul]
  refine EntriesLE.one.add (((across.pow v.e).smul
    (((u.entriesLE_eval along).mul (.const v.E)).mul (u.entriesLE_eval along.neg))).mono ?_)
  have := Int.ofNat_le.2 (Nat.mul_le_mul_left (q ^ i) hd)
  push_cast [pow_add] at this ⊢
  linarith

theorem entriesLE_telescoped (hd : 2 * u.e * q ^ s ≤ d * v.e) (k : ℕ) :
    EntriesLE d u.e (telescoped u v s k (x : F[X][X]) y) := by
  have product : EntriesLE d 0 (descendingProduct (conjugate u v s (x : F[X][X]) y) k) := by
    induction k with
    | zero => exact .one
    | succ k ih => exact (entriesLE_conjugate u v hd k).mul ih
  exact (product.mul (u.entriesLE_eval (D := 1) .x)).mono (by simp)

/-- What Lemma 5.2 says of the direction of `x`. Modulo `x ^ P`, the matrix `A` agrees with one whose monomials `xⁱ yʲ`
have `i ≤ e + d j`, and which is multiplied by `u(t)` when `x` is translated by `t`. -/
def Follows (d P : ℕ) (A : Matrix n n F[X][X]) : Prop :=
  ∃ V : Matrix n n F[X][X], (∃ Z : Matrix n n F[X][X], A = V + (x ^ P : F[X][X]) • Z) ∧ EntriesLE d u.e V ∧
    ∀ t, (shift t).mapMatrix V = u.eval (algebraMap F F[X][X] t) * V

theorem follows_telescoped (hd : 2 * u.e * q ^ s ≤ d * v.e) (k : ℕ) :
    u.Follows d (q ^ k) (u.eval (-x ^ q ^ k) * telescoped u v s k x y) := by
  refine ⟨telescoped u v s k x y, ?_, entriesLE_telescoped u v hd k, fun t => ?_⟩
  · obtain ⟨i, hi⟩ := u.e_eq_pow
    obtain ⟨c, hc⟩ : (x ^ q ^ k : F[X][X]) ∣ (-x ^ q ^ k) ^ u.e :=
      dvd_pow ⟨-1, by ring⟩ (hi ▸ pow_ne_zero i (Fact.out : p.Prime).ne_zero)
    exact ⟨_, by rw [eval, add_mul, one_mul, hc, mul_smul, Matrix.smul_mul]⟩
  · rw [map_telescoped, shift_x, shift_y, telescoped_add]

/-- **Lemma 5.2,** for the rows. -/
theorem follows_rows (hd : 2 * u.e ≤ d * v.e) (k : ℕ) : u.Follows d (q ^ k) (W u v k x y) := by
  rw [W_eq_row]
  exact follows_telescoped u v (by simpa using hd) k

/-- **Lemma 5.2,** for the columns, with the two variables exchanged. The condition has an extra factor `q`, because one
of the two factors of `B` has to come first. -/
theorem follows_columns (hd : 2 * v.e * q ≤ d * u.e) (k : ℕ) : v.Follows d (q ^ k) (W u v k y x) := by
  rw [W_eq_column]
  exact follows_telescoped v u (by simpa using hd) k

end Step

end Lueck
