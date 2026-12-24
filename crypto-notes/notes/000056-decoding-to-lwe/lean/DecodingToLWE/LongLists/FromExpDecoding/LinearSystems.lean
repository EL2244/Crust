import DecodingToLWE.LongLists.Formulas

/-! # Linear algebra in small depth

A square system of `2 ^ k` equations modulo 2 is solved by formulas of depth O(k²). The paper cites Mulmuley for this. Here
Cramer's rule reduces it to determinants, and these are computed by Chistov's method: the inverse of the power series
det(1 - z A) is a product of diagonal entries of geometric series of matrices. -/

noncomputable section
namespace DecodingToLWE
open Matrix Polynomial Finset
local prefix:max "#" => Fintype.card
local notation "𝔽" => ZMod 2
variable {N : Type} [Fintype N] [DecidableEq N]

/-! ## Chistov's identity -/

namespace Chistov
variable {R : Type} [CommRing R]

/-- The matrix with only the rows in `T` kept. -/
def keep (T : Finset N) (A : Matrix N N R) : Matrix N N R := of fun i j => if i ∈ T then A i j else 0

/-- The diagonal entry `i` of the inverse of 1 - z A, up to order `L`. -/
def ratio (z : R) (L : ℕ) (A : Matrix N N R) (i : N) : R := ∑ n ∈ range L, ((z • A) ^ n) i i

/-- By Cramer's rule this entry is the ratio of two consecutive determinants. -/
theorem det_ratio (z : R) (L : ℕ) (A : Matrix N N R) {T : Finset N} {i : N} (new : i ∉ T) :
    z ^ L ∣ (1 - z • keep T A).det - (1 - z • keep (insert i T) A).det * ratio z L (keep (insert i T) A) i := by
  have minor : (1 - z • keep T A).det = adjugate (1 - z • keep (insert i T) A) i i := by
    rw [adjugate_apply]; congr 1; ext a b
    by_cases e : a = i
    · subst e; simp [keep, new, Matrix.one_apply, Pi.single_apply, eq_comm]
    · simp [keep, e]
  generalize keep (insert i T) A = M at minor
  have geometric := congrArg (fun G : Matrix N N R => (adjugate (1 - z • M : Matrix N N R) * G : Matrix N N R) i i)
    (mul_neg_geom_sum (z • M) L)
  beta_reduce at geometric
  rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    at geometric
  rw [minor, ratio, geometric, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, _root_.smul_pow, Matrix.mul_smul,
    Matrix.smul_apply, smul_eq_mul, sub_sub_cancel]
  exact dvd_mul_right _ _

/-- **The product of the ratios telescopes to the inverse of the determinant.** -/
theorem prod_ratio (z : R) (L : ℕ) (T : Finset N) : ∃ U : N → Finset N, ∀ A : Matrix N N R,
    z ^ L ∣ 1 - (1 - z • keep T A).det * ∏ i ∈ T, ratio z L (keep (U i) A) i := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, fun A => by rw [show keep ∅ A = 0 by ext; simp [keep]]; simp⟩
  | insert i T new ih =>
    obtain ⟨U, h⟩ := ih
    refine ⟨Function.update U i (insert i T), fun A => ?_⟩
    obtain ⟨a, ha⟩ := h A
    obtain ⟨b, hb⟩ := det_ratio z L A new
    rw [prod_insert new, Function.update_self,
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (show j ≠ i from fun e => new (e ▸ hj))]]
    exact ⟨a + b * ∏ i ∈ T, ratio z L (keep (U i) A) i, by linear_combination ha + (∏ i ∈ T, ratio z L (keep (U i) A) i) * hb⟩

/-- A power series is inverted by a geometric series. -/
theorem coeff_of_inverse {L : ℕ} {p q : 𝔽[X]} (inverse : X ^ L ∣ 1 - p * q) {n : ℕ} (hn : n < L) :
    p.coeff n = (∑ i ∈ range L, (1 - q) ^ i).coeff n := by
  have unit : X ∣ 1 - q := by
    have := X_pow_dvd_iff.1 inverse 0 (by omega)
    rw [coeff_sub, coeff_one_zero, mul_coeff_zero] at this
    rw [X_dvd_iff, coeff_sub, coeff_one_zero]
    exact (by decide : ∀ u v : 𝔽, 1 - u * v = 0 → 1 - v = 0) _ _ this
  obtain ⟨a, ha⟩ := inverse
  obtain ⟨b, hb⟩ := pow_dvd_pow_of_dvd unit L
  have geometric := mul_neg_geom_sum (1 - q) L
  generalize ∑ i ∈ range L, (1 - q) ^ i = G at geometric
  rw [hb] at geometric
  rw [← sub_eq_zero, ← coeff_sub]
  exact X_pow_dvd_iff.1 ⟨p * b - G * a, by linear_combination -G * ha - p * geometric⟩ n hn

/-- The determinant of A is the value of det(1 - z (1 - A)) at z = 1. -/
theorem det_eq_sum_coeff (A : Matrix N N 𝔽) {L : ℕ} (hL : #N < L) : A.det = ∑ n ∈ range L, (1 - A).charpolyRev.coeff n := by
  have degree : (1 - A).charpolyRev.natDegree ≤ #N := by
    rw [← reverse_charpoly, ← charpoly_natDegree_eq_dim (1 - A)]
    exact reverse_natDegree_le _
  have value := eval_eq_sum_range' (degree.trans_lt hL) 1
  simp only [one_pow, mul_one] at value
  rw [← value, charpolyRev, ← coe_evalRingHom, RingHom.map_det]
  congr 1; ext i j
  by_cases e : i = j <;> simp [e]

end Chistov

/-! ## Long products -/

variable {Ct J Seg I : Type} [Layout Ct] {d k : ℕ}

/-- `S d` is a class of functions of depth `d`, in which a multiplication adds `w` to the depth. -/
structure MulDepth {X Y M : Type} [Monoid M] (S : ℕ → (X → Y → M) → Prop) (w : ℕ) : Prop where
  one : ∀ d, S d fun _ _ => 1
  mul : ∀ {d f h}, S d f → S d h → S (d + w) fun ct x => f ct x * h ct x

namespace MulDepth
variable {X Y M : Type} {S : ℕ → (X → Y → M) → Prop} {w : ℕ}

/-- Then a product of `2 ^ k` factors adds `w k`. -/
theorem list [Monoid M] (m : MulDepth S w) {f : I → X → Y → M} (h : ∀ i, S d (f i)) (L : List I) (few : L.length ≤ 2 ^ k) :
    S (d + w * k) fun ct x => (L.map fun i => f i ct x).prod :=
  halving (fun k L => S (d + w * k) fun ct x => (L.map fun i => f i ct x).prod) (m.one _) (fun i => by simpa using h i)
    (fun k K L a b => by simpa only [List.map_append, List.prod_append, Nat.mul_succ, add_assoc] using m.mul a b) k L few

theorem pow [Monoid M] (m : MulDepth S w) {f : X → Y → M} (h : S d f) {n : ℕ} (few : n ≤ 2 ^ k) :
    S (d + w * k) fun ct x => f ct x ^ n := by
  simpa using m.list (k := k) (fun _ : Unit => h) (List.replicate n ()) (by simpa using few)

theorem prod [CommMonoid M] (m : MulDepth S w) {f : I → X → Y → M} (h : ∀ i, S d (f i)) {T : Finset I} (few : T.card ≤ 2 ^ k) :
    S (d + w * k) fun ct x => ∏ i ∈ T, f i ct x := by
  obtain ⟨⟨L⟩, _⟩ := T
  exact m.list h L few

end MulDepth

/-! ## Power series -/

/-- The first `2 ^ k` coefficients of `p` have formulas of depth `d`. -/
def ShallowSeries (k d : ℕ) (p : Ct → (J → Seg) → 𝔽[X]) : Prop := ∀ n < 2 ^ k, Shallow d fun ct x => (p ct x).coeff n

namespace ShallowSeries

theorem of_bit {f : Ct → (J → Seg) → 𝔽} (h : Shallow d f) (φ : 𝔽 → 𝔽[X]) : ShallowSeries k (d + 1) fun ct x => φ (f ct x) :=
  fun n _ => h.map fun b => (φ b).coeff n

theorem one_sub {p : Ct → (J → Seg) → 𝔽[X]} (h : ShallowSeries k d p) : ShallowSeries k (d + 1) fun ct x => 1 - p ct x :=
  fun n hn => ((Shallow.const _).sub (h n hn)).congr fun _ _ => coeff_sub _ _ _

theorem sum {p : I → Ct → (J → Seg) → 𝔽[X]} {T : Finset I} (h : ∀ i ∈ T, ShallowSeries k d (p i)) (few : T.card ≤ 2 ^ k) :
    ShallowSeries k (d + k) fun ct x => ∑ i ∈ T, p i ct x :=
  fun n hn => (Shallow.sum (fun i hi => h i hi n hn) few).congr fun _ _ => finsetSum_coeff _ _ _

/-- A coefficient of a product is a sum of at most `2 ^ k` products. -/
theorem products : MulDepth (ShallowSeries (Ct := Ct) (J := J) (Seg := Seg) k) (k + 1) where
  one _ _ _ := .const _
  mul left right n hn := by
    refine ((Shallow.sum (k := k) (T := antidiagonal n) (fun m hm => (left m.1 ?_).mul (right m.2 ?_))
      (by rw [Nat.card_antidiagonal]; exact hn)).le (by omega)).congr fun _ _ => coeff_mul _ _ _
    all_goals have := HasAntidiagonal.mem_antidiagonal.1 hm; omega

theorem matrix_products (hN : #N ≤ 2 ^ k) :
    MulDepth (fun d (A : Ct → (J → Seg) → Matrix N N 𝔽[X]) => ∀ i j, ShallowSeries k d fun ct x => A ct x i j) (2 * k + 1) where
  one _ i j n _ := .const (((1 : Matrix N N 𝔽[X]) i j).coeff n)
  mul left right i j n hn :=
    ((sum (T := univ) (fun m _ => products.mul (left i m) (right m j)) hN n hn).le (by omega)).congr fun _ _ => rfl

end ShallowSeries

/-! ## Determinants -/

variable {A : Ct → (J → Seg) → Matrix N N 𝔽}

open Chistov ShallowSeries in
/-- **A determinant has depth O(k²).** -/
theorem Shallow.det (h : ∀ i j, Shallow d fun ct x => A ct x i j) (hN : #N ≤ 2 ^ k) :
    Shallow (d + 20 * (k + 1) ^ 2) fun ct x => (A ct x).det := by
  have lt : #N < 2 ^ (k + 1) := hN.trans_lt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k))
  obtain ⟨U, identity⟩ := prod_ratio (X : 𝔽[X]) (2 ^ (k + 1)) (univ : Finset N)
  have entries (T i j) : ShallowSeries (k + 1) (d + 1) fun ct x => ((X : 𝔽[X]) • keep T ((1 - A ct x).map C)) i j :=
    of_bit (h i j) fun b => X * if i ∈ T then C ((1 : Matrix N N 𝔽) i j - b) else 0
  have ratios (i) := ShallowSeries.sum (fun n hn => (matrix_products lt.le).pow (k := k + 1)
    (f := fun ct x => (X : 𝔽[X]) • keep (U i) ((1 - A ct x).map C)) (entries (U i)) (mem_range.1 hn).le i i) (card_range _).le
  have inverse := products.prod (T := univ) ratios lt.le
  have series := ShallowSeries.sum (fun n hn => products.pow (k := k + 1) inverse.one_sub (mem_range.1 hn).le) (card_range _).le
  refine ((Shallow.sum (fun n hn => series n (mem_range.1 hn)) (card_range _).le).le (by ring_nf; omega)).congr fun ct x => ?_
  replace identity := identity ((1 - A ct x).map C)
  rw [show keep univ ((1 - A ct x).map C) = (1 - A ct x).map C from Matrix.ext fun i _ => ite_eq_left (mem_univ i)] at identity
  exact (det_eq_sum_coeff _ lt).trans (sum_congr rfl fun n hn => coeff_of_inverse identity (mem_range.1 hn))

/-- So has the solution of a system, by Cramer's rule. -/
theorem Shallow.cramer {y : Ct → (J → Seg) → N → 𝔽} (hA : ∀ i j, Shallow d fun ct x => A ct x i j)
    (hy : ∀ i, Shallow d fun ct x => y ct x i) (hN : #N ≤ 2 ^ k) (m : N) :
    Shallow (d + 20 * (k + 1) ^ 2) fun ct x => Matrix.cramer (A ct x) (y ct x) m :=
  Shallow.det (A := fun ct x => (A ct x).updateCol m (y ct x))
    (fun i j => (Shallow.ite (j = m) (hy i) (hA i j)).congr fun _ _ => updateCol_apply) hN

end DecodingToLWE
