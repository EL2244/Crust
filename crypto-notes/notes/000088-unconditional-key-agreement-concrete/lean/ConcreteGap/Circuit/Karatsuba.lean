import ConcreteGap.Circuit.Routing
import ConcreteGap.Extraction.Field

/-!
# Sums of products of polynomials

The hash function needs many sums of products, whose factors come from one pool. Karatsuba's method is applied to all of
them at once: each factor is split only once, and each sum is put together only once.
-/

noncomputable section
namespace ConcreteGap.Circuit
open Complexity
open Polynomial hiding ext
open Finset hiding ext

variable {α ι : Type} [Coded ι] {e : α → Tree} {Γ : Scope α ι}

/-- The polynomial whose coefficients are the first `n` bits of `x`. -/
def polyOf (n : ℕ) (x : ℕ → F2) : F2[X] := ofFn n fun i => x i

theorem polyOf_eq_sum (n : ℕ) (x : ℕ → F2) : polyOf n x = ∑ i ∈ range n, monomial i (x i) := by
  rw [polyOf, ofFn_eq_sum_monomial, sum_range]

theorem polyOf_double (h : ℕ) (x : ℕ → F2) : polyOf (h + h) x = polyOf h x + X ^ h * polyOf h fun i => x (h + i) := by
  simp only [polyOf_eq_sum, sum_range_add, mul_sum, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

theorem polyOf_add (n : ℕ) (x y : ℕ → F2) : (polyOf n fun i => x i + y i) = polyOf n x + polyOf n y :=
  (ofFn n).map_add (x ·) (y ·)

/-- A list of products of members of a pool. Each is added to one of several sums. -/
structure Products where
  count : ℕ
  (left right target : ℕ → ℕ)

/-- The sum with the number `o`, for the pool `x`. -/
def Products.sum {R : Type} [Semiring R] (T : Products) (x : ℕ → R) (o : ℕ) : R :=
  ∑ h ∈ range T.count with T.target h = o, x (T.left h) * x (T.right h)

theorem Products.map_sum {R R' : Type} [Semiring R] [Semiring R'] (T : Products) (φ : R →+* R') (x : ℕ → R) (o : ℕ) :
    φ (T.sum x o) = T.sum (fun k => φ (x k)) o := by
  simp only [Products.sum, _root_.map_sum, map_mul]

theorem Products.coeff_sum (T : Products) (b : ℕ) (x : ℕ → ℕ → F2) (o i : ℕ) :
    (T.sum (fun k => polyOf b (x k)) o).coeff i = ∑ h ∈ range T.count, ∑ u ∈ range b, ∑ v ∈ range b,
      if T.target h = o ∧ u + v = i then x (T.left h) u * x (T.right h) v else 0 := by
  simp only [Products.sum, polyOf_eq_sum, sum_mul_sum, monomial_mul_monomial, finsetSum_coeff, coeff_monomial]
  rw [sum_filter]
  exact sum_congr rfl fun h _ => by split_ifs <;> simp [*]

theorem Products.coeff_sum_of_le (T : Products) {b i : ℕ} (x : ℕ → ℕ → F2) (o : ℕ) (high : 2 * b ≤ i) :
    (T.sum (fun k => polyOf b (x k)) o).coeff i = 0 :=
  (T.coeff_sum b x o i).trans <| sum_eq_zero fun _ _ => sum_eq_zero fun u hu => sum_eq_zero fun v hv =>
    ite_eq_right (by rw [mem_range] at hu hv; omega)

/-- Karatsuba's identity. -/
theorem Products.karatsuba {R : Type} [CommRing R] (T : Products) (low high : ℕ → R) (z : R) (o : ℕ) :
    T.sum (fun k => low k + z * high k) o =
      T.sum low o + z * (T.sum (fun k => low k + high k) o - T.sum low o - T.sum high o + z * T.sum high o) := by
  simp only [Products.sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- The printer knows the list, and its factors lie in a pool of `n`. -/
structure Products.Printed (e : α → Tree) (T : α → Products) (n : α → ℕ) : Prop where
  count : PTime e fun a => (T a).count
  left : PTime (counted e) fun p => (T p.1).left p.2
  right : PTime (counted e) fun p => (T p.1).right p.2
  target : PTime (counted e) fun p => (T p.1).target p.2
  pool : PTime e n
  inside : ∀ a, ∀ h < (T a).count, (T a).left h < n a ∧ (T a).right h < n a

/-- The gates for `r` sums of `d` products in all, from a pool of `n`, with `k` levels of recursion above length `b`. -/
def karatsubaCost (b n d r : ℕ) : (k : ℕ) → ℕ
  | 0 => d * b * b * 2
  | k + 1 => 3 * karatsubaCost b n d r k + (n + 6 * r) * (b * 2 ^ k)

/-- All sums of products, with `k` levels of recursion above the schoolbook method. -/
theorem Mat.karatsuba {T : α → Products} {b n r : α → ℕ} (printed : Products.Printed e T n) (hb : PTime e b) (hr : PTime e r)
    (k : ℕ) {x : α → ℕ → ℕ → F2} (pool : Mat e Γ free n (fun a => b a * 2 ^ k) x) :
    Mat e Γ (fun a => karatsubaCost (b a) (n a) (T a).count (r a) k) r (fun a => 2 * (b a * 2 ^ k))
      fun a o i => ((T a).sum (fun j => polyOf (b a * 2 ^ k) (x a j)) o).coeff i := by
  obtain ⟨hcount, hleft, hright, htarget, hn, inside⟩ := printed
  induction k generalizing ι x with
  | zero =>
    simp only [pow_zero, mul_one] at pool ⊢
    -- The term `t` multiplies two coefficients in one product.
    have valid {a t} (ht : t < (T a).count * b a * b a) :=
      And.intro (inside a _ (div_mod_lt (div_mod_lt ht).1).1) (And.intro (div_mod_lt (div_mod_lt ht).1).2 (div_mod_lt ht).2)
    refine .as (Mat.entries r (fun a => 2 * b a) (Bit.sumWhere (fun p => (T p.1.1).count * b p.1.1 * b p.1.1)
      (fun p => (T p.1.1.1).target (p.2 / b p.1.1.1 / b p.1.1.1) = p.1.1.2 ∧
        p.2 / b p.1.1.1 % b p.1.1.1 + p.2 % b p.1.1.1 = p.1.2)
      (Bit.mul
        (pool.get (fun p => ((T p.1.1.1).left (p.2 / b p.1.1.1 / b p.1.1.1), p.2 / b p.1.1.1 % b p.1.1.1))
          fun _ live => ⟨(valid live.1.2).1.1, (valid live.1.2).2.1⟩)
        (pool.get (fun p => ((T p.1.1.1).right (p.2 / b p.1.1.1 / b p.1.1.1), p.2 % b p.1.1.1))
          fun _ live => ⟨(valid live.1.2).1.2, (valid live.1.2).2.2⟩)))) (fun a _ k _ => ?_) fun a _ => ?_
    · rw [Products.coeff_sum, ← sum_div_mod, ← sum_div_mod, sum_filter]
    · have once (u v : ℕ) : ∑ o ∈ range (r a), ∑ i ∈ range (2 * b a), (if u = o ∧ v = i then 2 else 0) ≤ 2 := by
        rw [← sum_product', sum_congr rfl fun w _ => if_congr (Prod.ext_iff (x := (u, v)) (y := w)).symm rfl rfl, sum_ite_eq]
        split <;> omega
      simp only [sum_filter]
      rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
      exact (sum_le_sum fun t _ => once _ _).trans (by simp [karatsubaCost])
  | succ k ih =>
    obtain ⟨h, length⟩ : ∃ h : α → ℕ, ∀ a, b a * 2 ^ k = h a := ⟨_, fun _ => rfl⟩
    have hh : PTime e h := PTime.congr (f := fun a => b a * 2 ^ k) (by ptime) fun a => (length a).symm
    have double (a) : b a * 2 ^ (k + 1) = h a + h a := by rw [← length]; ring
    simp only [karatsubaCost, length, double] at ih pool ⊢
    refine .as (let_bits sums := Mat.entries n h
        (Bit.add (pool.get fun p => (p.1.2, p.2)) (pool.get fun p => (p.1.2, h p.1.1 + p.2)));
      let_bits mid := ih (x := fun a j i => x a j i + x a j (h a + i)) sums;
      let_bits low := ih (x := x) (pool.block n h fun _ j i => (j, i));
      let_bits high := ih (x := fun a j i => x a j (h a + i)) (pool.block n h fun a j i => (j, h a + i));
      Mat.entries r (fun a => 2 * (h a + h a)) <| Bit.ite (fun p => h p.1.1 ≤ p.2 ∧ p.2 < 3 * h p.1.1)
        (Bit.add (Bit.ite (fun p => p.2 < 2 * h p.1.1) (low.get fun p => (p.1.2, p.2))
            (high.get fun p => (p.1.2, p.2 - h p.1.1 - h p.1.1)))
          (Bit.op (· - ·) (Bit.op (· - ·) (mid.get fun p => (p.1.2, p.2 - h p.1.1)) (low.get fun p => (p.1.2, p.2 - h p.1.1)))
            (high.get fun p => (p.1.2, p.2 - h p.1.1))))
        (Bit.ite (fun p => p.2 < h p.1.1) (low.get fun p => (p.1.2, p.2)) (high.get fun p => (p.1.2, p.2 - h p.1.1 - h p.1.1))))
      (fun a _ ⟨o, i⟩ _ => ?_) fun a _ => ?_
    · have vanishes (x) {i} := (T a).coeff_sum_of_le (b := h a) (i := i) x o
      simp only [polyOf_double, Products.karatsuba, ← polyOf_add, coeff_add, coeff_sub, coeff_X_pow_mul']
      split_ifs <;> first | omega | simp (disch := omega) only [vanishes] <;> ring1 | ring1
    · have middle : {i ∈ range (2 * (h a + h a)) | h a ≤ i ∧ i < 3 * h a} = Ico (h a) (3 * h a) := by ext; simp; omega
      tally
      rw [← sum_filter, middle, sum_const, Nat.card_Ico, show 3 * h a - h a = 2 * h a by omega, smul_eq_mul]
      exact Nat.le_of_eq (by ring)

end ConcreteGap.Circuit
