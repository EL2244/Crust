import Tanner.Truncated

/-!
# Periodic matrices (Appendix B.1)

The paper works with upper triangular `ℤ × ℤ` matrices of period `3`, whose entries of height more than `m` are
discarded. We store the entry `(a, a + n)`, of height `n`, as the coefficient of `z ^ n` in the entry `(a, a + n)` of a
`3 × 3` matrix over `F[z] / (z ^ (m + 1))`. This gives the ring and its determinant at once; the paper's `t` is `z³`.
After this file, a periodic matrix is used only through its entries `x.entry a n`.
-/

noncomputable section

namespace Tanner.Twists
open Finset Truncated

variable {F : Type} [Field F] {m n l l' : ℕ}

theorem cases_mod_three : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide

theorem sum_mod_three {M : Type} [AddCommMonoid M] (f : ZMod 3 → M) : ∑ a, f a = f 0 + f 1 + f 2 := Fin.sum_univ_three f

variable (F m) in
/-- The matrices in which `z ^ n` occurs only in the entries `(a, a + n)`. -/
def periodicSubring : Subalgebra F (Matrix (ZMod 3) (ZMod 3) (Truncated F m)) where
  carrier := {x | ∀ (a b : ZMod 3) (n : ℕ), b ≠ a + n → coeff n (x a b) = 0}
  add_mem' hx hy a b n h := by rw [Matrix.add_apply, map_add, hx a b n h, hy a b n h, add_zero]
  algebraMap_mem' c a b n h := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, map_smul]
    obtain rfl | ne := eq_or_ne a b
    · rw [Matrix.one_apply_eq, coeff_one, ite_eq_right fun hn => h (by simp [hn]), smul_zero]
    · rw [Matrix.one_apply_ne ne, map_zero, smul_zero]
  mul_mem' {x y} hx hy a b n h := by
    obtain hn | hn := Nat.lt_or_ge m n
    · exact coeff_of_lt hn _
    simp only [Matrix.mul_apply, map_sum, coeff_mul hn]
    refine sum_eq_zero fun c _ => sum_eq_zero fun i hi => ?_
    obtain rfl | ne := eq_or_ne c (a + i)
    · rw [hy _ b (n - i) (by rwa [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' (mem_range_succ_iff.1 hi)]), mul_zero]
    · rw [hx a c i ne, zero_mul]

variable (F m) in
/-- The ring of periodic matrices, with the entries of height more than `m` discarded. -/
def Periodic : Type := periodicSubring F m

namespace Periodic

instance : Ring (Periodic F m) := inferInstanceAs (Ring (periodicSubring F m))

instance [Finite F] : Finite (Periodic F m) := inferInstanceAs (Finite (periodicSubring F m))

/-- A periodic matrix as a `3 × 3` matrix of truncated polynomials. -/
def toMatrix : Periodic F m →+* Matrix (ZMod 3) (ZMod 3) (Truncated F m) := (periodicSubring F m).val.toRingHom

/-! ## Entries -/

/-- The entry `(a, a + n)`, which has height `n`. -/
def entry (x : Periodic F m) (a : ZMod 3) (n : ℕ) : F := coeff n (toMatrix x a (a + n))

variable {x y : Periodic F m} {a b : ZMod 3}

theorem coeff_toMatrix : coeff n (toMatrix x a b) = if b = a + n then x.entry a n else 0 := by
  split_ifs with h
  · rw [h, entry]
  · exact x.2 a b n h

theorem ext (h : ∀ a, ∀ n ≤ m, x.entry a n = y.entry a n) : x = y := by
  have : toMatrix x = toMatrix y :=
    Matrix.ext fun a b => Truncated.ext fun n hn => by rw [coeff_toMatrix, coeff_toMatrix, h a n hn]
  exact Subtype.ext this

theorem entry_of_lt (hn : m < n) : x.entry a n = 0 := coeff_of_lt hn _

@[simp] theorem entry_zero : (0 : Periodic F m).entry a n = 0 := by simp [entry]

@[simp] theorem entry_add : (x + y).entry a n = x.entry a n + y.entry a n := by simp [entry]

@[simp] theorem entry_neg : (-x).entry a n = -x.entry a n := by simp [entry]

@[simp] theorem entry_sub : (x - y).entry a n = x.entry a n - y.entry a n := by simp [entry]

theorem entry_one : (1 : Periodic F m).entry a n = if n = 0 then 1 else 0 := by
  rw [entry, map_one, Matrix.one_apply]
  by_cases h : a = a + n
  · rw [ite_eq_left h, coeff_one]
  · rw [ite_eq_right h, map_zero, ite_eq_right fun hn => h (by simp [hn])]

/-- Periodic matrices multiply like infinite upper triangular matrices. -/
theorem entry_mul (hn : n ≤ m) : (x * y).entry a n = ∑ i ∈ range (n + 1), x.entry a i * y.entry (a + i) (n - i) := by
  rw [entry, map_mul, Matrix.mul_apply, map_sum]
  simp only [coeff_mul hn]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single (a + i) (fun c _ ne => by rw [coeff_toMatrix, ite_eq_right ne, zero_mul]) (by simp), entry, entry,
    add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' (mem_range_succ_iff.1 hi)]

/-- The periodic matrix with the entry `c a n` at `(a, a + n)`. -/
def of (m : ℕ) (c : ZMod 3 → ℕ → F) : Periodic F m :=
  ⟨.of fun a b => ofCoeffs m fun n => if b = a + n then c a n else 0, fun a b n h =>
    (Nat.lt_or_ge m n).elim (coeff_of_lt · _) fun hn => by rw [Matrix.of_apply, coeff_ofCoeffs hn, ite_eq_right h]⟩

theorem entry_of (hn : n ≤ m) (c : ZMod 3 → ℕ → F) : (of m c).entry a n = c a n := by
  have : toMatrix (of m c) = .of fun a b => ofCoeffs m fun n => if b = a + n then c a n else 0 := rfl
  rw [entry, this, Matrix.of_apply, coeff_ofCoeffs hn, ite_eq_left rfl]

/-- The paper's `c E_{a, a + n}`. -/
def single (m : ℕ) (a : ZMod 3) (n : ℕ) (c : F) : Periodic F m := of m fun b l => if b = a ∧ l = n then c else 0

theorem entry_single (hl : l ≤ m) (c : F) : (single m a n c).entry b l = if b = a ∧ l = n then c else 0 :=
  entry_of hl _

@[simp] theorem single_zero : single m a n (0 : F) = 0 := ext fun b l hl => by simp [entry_single hl]

theorem single_add (c d : F) : single m a n (c + d) = single m a n c + single m a n d :=
  ext fun b l hl => by simp only [entry_add, entry_single hl]; split_ifs <;> simp

theorem entry_single_mul (hl : l ≤ m) (c : F) :
    (single m a n c * y).entry b l = if b = a ∧ n ≤ l then c * y.entry (a + n) (l - n) else 0 := by
  rw [entry_mul hl, sum_congr rfl fun i hi => by rw [entry_single ((mem_range_succ_iff.1 hi).trans hl)]]
  by_cases h : b = a <;> simp [h, Nat.lt_succ_iff]

/-- Multiplying on the right by `c E_{a, a + n}` moves `c` times the column `a` to the column `a + n`. -/
theorem entry_mul_single (hl : l ≤ m) (c : F) :
    (x * single m a n c).entry b l = if n ≤ l ∧ b + (l - n : ℕ) = a then x.entry b (l - n) * c else 0 := by
  rw [entry_mul hl, sum_eq_single_of_mem (l - n) (mem_range.2 (by omega)), entry_single (by omega)]
  · simp only [mul_ite, mul_zero, show l - (l - n) = n ↔ n ≤ l by omega, and_comm]
  · intro i hi ne
    have := mem_range.1 hi
    rw [entry_single (by omega), ite_eq_right (by omega), mul_zero]

theorem single_mul_single (c d : F) :
    single m a n c * single m b l d = if a + n = b then single m a (n + l) (c * d) else 0 := by
  refine ext fun r i hi => ?_
  rw [entry_single_mul hi, entry_single (by omega)]
  by_cases h : a + n = b
  · rw [ite_eq_left h, entry_single hi]
    grind
  · simp [h]

/-! ## The ideals `ℛₗ` -/

/-- `x` lies in `ℛₗ`: its entries of height less than `l` vanish. -/
def VanishesBelow (x : Periodic F m) (l : ℕ) : Prop := ∀ a, ∀ n < l, x.entry a n = 0

theorem vanishesBelow_zero (x : Periodic F m) : x.VanishesBelow 0 := fun _ _ h => absurd h (Nat.not_lt_zero _)

theorem vanishesBelow_single (c : F) : (single m a n c).VanishesBelow n := fun _ l hl =>
  (Nat.lt_or_ge m l).elim entry_of_lt fun hm => by rw [entry_single hm, ite_eq_right (by omega)]

namespace VanishesBelow

theorem mono (hx : x.VanishesBelow l) (h : l' ≤ l) : x.VanishesBelow l' := fun a n hn => hx a n (by omega)

theorem add (hx : x.VanishesBelow l) (hy : y.VanishesBelow l) : (x + y).VanishesBelow l := fun a n hn => by
  simp [hx a n hn, hy a n hn]

theorem sub (hx : x.VanishesBelow l) (hy : y.VanishesBelow l) : (x - y).VanishesBelow l := fun a n hn => by
  simp [hx a n hn, hy a n hn]

theorem mul (hx : x.VanishesBelow l) (hy : y.VanishesBelow l') : (x * y).VanishesBelow (l + l') := fun a n hn => by
  obtain hm | hm := Nat.lt_or_ge m n
  · exact entry_of_lt hm
  refine (entry_mul hm).trans (sum_eq_zero fun i hi => ?_)
  have := mem_range.1 hi
  obtain low | high := Nat.lt_or_ge i l
  · rw [hx a i low, zero_mul]
  · rw [hy _ (n - i) (by omega), mul_zero]

theorem mul_right (hx : x.VanishesBelow l) (y : Periodic F m) : (x * y).VanishesBelow l := hx.mul y.vanishesBelow_zero

theorem pow (hx : x.VanishesBelow 1) : ∀ k, (x ^ k).VanishesBelow k
  | 0 => vanishesBelow_zero _
  | k + 1 => pow_succ x k ▸ (pow hx k).mul hx

theorem eq_zero (hx : x.VanishesBelow l) (hl : m < l) : x = 0 :=
  ext fun a n hn => (hx a n (by omega)).trans entry_zero.symm

/-- A unitriangular matrix differs from `1` by a nilpotent, so it is invertible. -/
theorem isUnit (hx : (x - 1).VanishesBelow 1) : IsUnit x := by
  simpa using IsNilpotent.isUnit_one_add ⟨_, (hx.pow (m + 1)).eq_zero m.lt_succ_self⟩

end VanishesBelow

end Periodic

end Tanner.Twists
