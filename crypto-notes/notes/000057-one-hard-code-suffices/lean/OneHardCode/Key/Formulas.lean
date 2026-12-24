import OneHardCode.Objects.Conditions
import OneHardCode.Key.Chistov

/-!
# Formulas for the determinant

The short key needs formulas of size `2 ^ o(s)` for matrices of side `poly(s)`. So quasi-polynomial formulas are enough, in
place of the polynomial branching programs of the paper's Lemma 16.3. They come from Chistov's formula, with every long product
taken along a balanced tree.
-/

noncomputable section
namespace OneHardCode.Key
open Complexity Fintype

variable {X Y ι N : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype N] [DecidableEq N] {f g : X → F2} {c d e k : ℕ}

/-! ## Balanced products

`P d a` says that `a` can be computed in depth `d`. If one multiplication adds `c` to the depth, then `2 ^ k` factors add `k c`. -/

section
variable {A M : Type}

theorem balanced_list [Monoid M] {P : ℕ → M → Prop} (one : P d 1) (mul : ∀ d a b, P d a → P d b → P (d + c) (a * b)) (k : ℕ) :
    ∀ l : List M, l.length ≤ 2 ^ k → (∀ a ∈ l, P d a) → P (d + k * c) l.prod := by
  induction k with
  | zero =>
    rintro (_ | ⟨a, _ | _⟩) short h
    exacts [by simpa using one, by simpa using h, by simp at short]
  | succ k ih =>
    intro l short h
    rw [← l.take_append_drop (2 ^ k), List.prod_append, Nat.succ_mul, ← add_assoc]
    exact mul _ _ _ (ih _ (List.length_take_le _ _) fun a m => h a (List.mem_of_mem_take m))
      (ih _ (by rw [List.length_drop]; omega) fun a m => h a (List.mem_of_mem_drop m))

theorem balanced_pow [Monoid M] {P : ℕ → (A → M) → Prop} (one : P d 1) (mul : ∀ d a b, P d a → P d b → P (d + c) (a * b))
    {a : A → M} (h : P d a) {n : ℕ} (few : n ≤ 2 ^ k) : P (d + k * c) fun x => a x ^ n := by
  have := balanced_list one mul k (.replicate n a) (by simpa using few) fun _ m => List.eq_of_mem_replicate m ▸ h
  rwa [List.prod_replicate] at this

theorem balanced_prod [CommMonoid M] [Fintype ι] {P : ℕ → (A → M) → Prop} (one : P d 1)
    (mul : ∀ d a b, P d a → P d b → P (d + c) (a * b)) {a : ι → A → M} (h : ∀ i, P d (a i)) (few : card ι ≤ 2 ^ k) :
    P (d + k * c) fun x => ∏ i, a i x := by
  have := balanced_list one mul k (Finset.univ.toList.map a) (by simpa using few) (by simpa using h)
  rw [Finset.prod_map_toList] at this
  simpa only [← Finset.prod_apply] using this

end

/-! ## Formulas, by the logarithm of their size -/

/-- The function has a formula of size `2 ^ d`. -/
def Shallow (f : X → F2) (d : ℕ) : Prop := Formula f (2 ^ d)

namespace Shallow

theorem mono (h : Shallow f d) (le : d ≤ e) : Shallow f e := Formula.mono h (Nat.pow_le_pow_right two_pos le)

theorem congr (h : Shallow f d) (same : ∀ x, g x = f x) : Shallow g d := funext same ▸ h

theorem leaf (f : X → F2) (d : ℕ) (h : Affine f := by affine) : Shallow f d := (Formula.leaf h).mono Nat.one_le_two_pow

theorem const (a : F2) : Shallow (fun _ : X => a) d := leaf _ _ (.const a)

theorem add (h : Shallow f d) (h' : Shallow g d) : Shallow (fun x => f x + g x) (d + 1) := (Formula.add h h').mono (by omega)

theorem mul (h : Shallow f d) (h' : Shallow g d) : Shallow (fun x => f x * g x) (d + 1) := (Formula.mul h h').mono (by omega)

theorem map (h : Shallow f d) (φ : F2 → F2) : Shallow (fun x => φ (f x)) (d + 2) :=
  ((const (φ 0)).add ((const (φ 0 + φ 1)).mul h)).congr fun _ => F2.apply_eq φ _

theorem pre (h : Shallow f d) (a : Y → X) (linear : Affine a := by affine) : Shallow (fun y => f (a y)) d := by
  unfold Shallow at h ⊢
  generalize 2 ^ d = n at h
  induction h with
  | leaf h => exact .leaf (AffineIn.map linear h)
  | add _ _ h h' => exact .add h h'
  | mul _ _ h h' => exact .mul h h'
  | mono _ le h => exact .mono h le

theorem sum {s : Finset ι} {f : ι → X → F2} (h : ∀ i ∈ s, Shallow (f i) d) (few : s.card ≤ 2 ^ k) :
    Shallow (fun x => ∑ i ∈ s, f i x) (d + k) := by
  rcases s.eq_empty_or_nonempty with rfl | nonempty
  · exact const 0
  refine Formula.mono (m := 2 ^ d * s.card) ?_ (by rw [pow_add]; gcongr)
  clear few
  induction nonempty using Finset.Nonempty.cons_induction with
  | singleton i => simpa [Shallow] using h
  | cons i s new _ ih =>
    simp only [Finset.sum_cons, Finset.card_cons]
    exact (Formula.add (h i (by simp)) (ih fun j m => h j (by simp [m]))).mono (by linarith)

theorem prod [Fintype ι] {f : ι → X → F2} (h : ∀ i, Shallow (f i) d) (few : card ι ≤ 2 ^ k) :
    Shallow (fun x => ∏ i, f i x) (d + k) :=
  mono (balanced_prod (P := fun d f => Shallow f d) (c := 1) (const 1) (fun _ _ _ => mul) h few) (by omega)

end Shallow

/-! ## Power series, and the determinant -/

open Polynomial (C)

/-- The first `2 ^ k` coefficients of the power series have formulas of size `2 ^ d`. -/
def Series (k d : ℕ) (p : X → Polynomial F2) : Prop := ∀ n < 2 ^ k, Shallow (fun x => (p x).coeff n) d

namespace Series

theorem one : Series k d (1 : X → Polynomial F2) := fun n _ => .const (Polynomial.coeff 1 n)

theorem one_sub {p : X → Polynomial F2} (h : Series k d p) : Series k (d + 2) fun x => 1 - p x :=
  fun n low => ((h n low).map (Polynomial.coeff 1 n - ·)).congr fun _ => Polynomial.coeff_sub _ _ _

theorem sum {s : Finset ι} {p : ι → X → Polynomial F2} (h : ∀ i ∈ s, Series k d (p i)) (few : s.card ≤ 2 ^ k) :
    Series k (d + k) fun x => ∑ i ∈ s, p i x :=
  fun n low => (Shallow.sum (fun i m => h i m n low) few).congr fun _ => Polynomial.finsetSum_coeff _ _ _

theorem mul (d : ℕ) (p q : X → Polynomial F2) (hp : Series k d p) (hq : Series k d q) : Series k (d + (1 + k)) (p * q) := by
  intro n low
  have terms (m) (mem : m ∈ Finset.HasAntidiagonal.antidiagonal n) : Shallow (fun x => (p x).coeff m.1 * (q x).coeff m.2) (d + 1) :=
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 mem
    (hp m.1 (by omega)).mul (hq m.2 (by omega))
  exact ((Shallow.sum (k := k) terms (by simpa using low)).congr fun _ => Polynomial.coeff_mul _ _ _).mono (by omega)

theorem geometric {p : X → Polynomial F2} (h : Series k d p) :
    Series k (d + k * (1 + k) + k) fun x => ∑ n ∈ Finset.range (2 ^ k), p x ^ n :=
  sum (fun _ mem => balanced_pow one mul h (Finset.mem_range.1 mem).le) (Finset.card_range _).le

/-- The factors in Chistov's formula. -/
theorem ratio {A : X → Matrix N N F2} (h : ∀ i j, Shallow (fun x => A x i j) d) (size : card N ≤ 2 ^ k) (T : Finset N) (i : N) :
    Series k (d + 2 + k * (1 + k + k) + k) fun x => ratio .X (2 ^ k) (keep T ((1 - A x).map C)) i := by
  refine sum (fun n mem => ?_) (Finset.card_range _).le
  refine balanced_pow (P := fun d (B : X → Matrix N N (Polynomial F2)) => ∀ i j, Series k d fun x => B x i j)
    (a := fun x => (.X : Polynomial F2) • keep T ((1 - A x).map C))
    (fun i j n _ => .const ((1 : Matrix N N (Polynomial F2)) i j |>.coeff n))
    (fun d B B' hB hB' i j => ?_) (fun i j n _ => ?_) (Finset.mem_range.1 mem).le i i
  · rw [← add_assoc]
    exact sum (s := Finset.univ) (fun l _ => mul _ _ _ (hB i l) (hB' l j)) size
  · simp only [keep, Matrix.smul_apply, Matrix.of_apply, Matrix.map_apply, Matrix.sub_apply, smul_eq_mul]
    exact (h i j).map fun a => (Polynomial.X * if i ∈ T then C ((1 : Matrix N N F2) i j - a) else 0).coeff n

end Series

/-- A determinant of side below `2 ^ k` has a formula of size `2 ^ O(k²)`. -/
theorem Shallow.det {A : X → Matrix N N F2} (h : ∀ i j, Shallow (fun x => A x i j) d) (size : card N < 2 ^ k) :
    Shallow (fun x => (A x).det) (d + 4 * (k + 1) ^ 2) := by
  obtain ⟨T, inverse⟩ := chistov (N := N) (.X : Polynomial F2) (2 ^ k) Finset.univ
  simp only [keep_univ] at inverse
  have series := (balanced_prod Series.one Series.mul (fun i => Series.ratio h size.le (T i) i) size.le).one_sub.geometric
  refine ((sum (k := k) (fun n mem => series n (Finset.mem_range.1 mem)) (Finset.card_range _).le).congr fun x => ?_).mono ?_
  · rw [det_coeffs (A x) size]
    exact Finset.sum_congr rfl fun n mem => invert (inverse ((1 - A x).map C)) (Finset.mem_range.1 mem)
  · linarith only [k.zero_le]

end OneHardCode.Key
