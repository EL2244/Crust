import BeyondAlekhnovich.SecretList.BorderRank
import Shared.LinearAlgebra.Growth

/-!
# Rectangular matrix multiplication (Lemma 15.2)

A square matrix can be multiplied by a much wider one with hardly more multiplications than the wider matrix has
entries. This follows from a power of Schönhage's identity.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Filter

/-- There are matrices `l t ⊗ r t` of rank at most one, numbered by `T`, whose span contains `Z ⊗ I` for every matrix
`Z` with rows `X` and columns `Y`. Here `I` is the identity matrix on `N`. -/
def SpannedByRankOne (X Y N T : Type) [DecidableEq N] [Fintype T] : Prop :=
  ∃ (l : T → X × N → F2) (r : T → Y × N → F2), ∀ Z : X → Y → F2, ∃ c : T → F2,
    ∀ x a y b, (if a = b then Z x y else 0) = ∑ t, c t * (l t (x, a) * r t (y, b))

namespace SpannedByRankOne
variable {X Y N T X' Y' N' T' : Type} [DecidableEq N] [Fintype T]

/-- Passing to a submatrix, and adding zero matrices to the list. -/
theorem mono [Fintype X] [Fintype Y] [Fintype N] [Fintype X'] [Fintype Y'] [Fintype N'] [DecidableEq N'] [Fintype T']
    (h : SpannedByRankOne X Y N T) (hX : Fintype.card X' ≤ Fintype.card X) (hY : Fintype.card Y' ≤ Fintype.card Y)
    (hN : Fintype.card N' ≤ Fintype.card N) (hT : Fintype.card T ≤ Fintype.card T') : SpannedByRankOne X' Y' N' T' := by
  have := Classical.decEq T'
  obtain ⟨l, r, h⟩ := h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hX
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hY
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hN
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le hT
  refine ⟨fun t x => Function.extend s l 0 t (f x.1, e x.2), fun t y => Function.extend s r 0 t (g y.1, e y.2), fun Z => ?_⟩
  obtain ⟨c, hc⟩ := h (Function.extend f (fun x => Function.extend g (Z x) 0) 0)
  refine ⟨fun t' => ∑ t, if s t = t' then c t else 0, fun x a y b => ?_⟩
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simpa [s.injective.extend_apply, f.injective.extend_apply, g.injective.extend_apply, e.injective.eq_iff]
    using hc (f x) (e a) (g y) (e b)

/-- A block diagonal matrix, block by block. -/
theorem blocks (h : SpannedByRankOne X Y N T) (q : ℕ) : SpannedByRankOne X Y (Fin q × N) (T × Fin q) := by
  obtain ⟨l, r, h⟩ := h
  refine ⟨fun t x => if x.2.1 = t.2 then l t.1 (x.1, x.2.2) else 0, fun t y => if y.2.1 = t.2 then r t.1 (y.1, y.2.2) else 0,
    fun Z => ?_⟩
  obtain ⟨c, hc⟩ := h Z
  refine ⟨fun t => c t.1, fun x ⟨i, a⟩ y ⟨j, b⟩ => ?_⟩
  by_cases same : i = j <;> simp [Fintype.sum_prod_type, same, ← hc]

/-- Steps 2 and 3: the `b t`-th power of the identity, where `b = |A| + 1`, serves for matrices `Z` of side `b ^ t`. -/
theorem of_power (A : Type) [Fintype A] [DecidableEq A] (t : ℕ) :
    SpannedByRankOne (Fin t → Option A) (Fin t → Option A) (Fin t → Option A × (A → A × A))
      ((Fin t → Option A → Option (Option A × Option A)) × Fin (2 * Fintype.card (Option A) * Fintype.card (Fin t) + 1) ×
        Fin (2 * Fintype.card (Option A) * Fintype.card (Fin t) + 1)) := by
  obtain ⟨l, r, span⟩ := Schonhage.power (A := A)
  refine ⟨fun τ x => (∏ s, l (τ.1 s) (x.1 s, x.2 s)).coeff τ.2.1, fun τ y => (∏ s, r (τ.1 s) (y.1 s, y.2 s)).coeff τ.2.2,
    fun Z => ?_⟩
  obtain ⟨c, hc⟩ := (InBorderSpan.sum (fun p : (Fin t → Option A) × (Fin t → Option A) =>
    InBorderSpan.prod fun s => span (p.1 s) (p.2 s)) fun p => Z p.1 p.2).exact_span
  refine ⟨c, fun x a y b => Eq.trans ?_ (hc (fun s => (x s, a s)) fun s => (y s, b s))⟩
  simp only [Finset.prod_boole, Finset.mem_univ, forall_true_left]
  simp only [forall_and, ← funext_iff]
  rw [Finset.sum_eq_single (x, y) (fun p _ h => by rw [ite_eq_right fun e => h (Prod.ext e.1.symm e.2.1.symm), mul_zero]) (by simp)]
  simp

end SpannedByRankOne

/-- The `b`-th power of the identity, for `b = 2 ^ r + 1`, loses only a factor that does not depend on `r`. -/
theorem exists_constant_loss : ∃ e : ℕ, ∀ a : ℕ, 0 < a →
    ((a + 1) * (a + 1) + 1) ^ (a + 1) ≤ 2 ^ e * a * ((a + 1) * (a * a) ^ a) := by
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (Real.exp 4) (one_lt_two (α := ℝ))
  refine ⟨e + 2, fun a pos => ?_⟩
  have ha : (1 : ℝ) ≤ a := Nat.one_le_cast.2 pos
  have base : ((a + 1) * (a + 1) + 1 : ℝ) ≤ a * a * Real.exp (4 / a) :=
    calc _ ≤ (a * a + 4 * a : ℝ) := by nlinarith
      _ = a * a * (4 / a + 1) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
  have power : ((a + 1) * (a + 1) + 1 : ℝ) ^ a ≤ (a * a) ^ a * 2 ^ e :=
    calc _ ≤ (a * a * Real.exp (4 / a)) ^ a := by gcongr
      _ = (a * a : ℝ) ^ a * Real.exp 4 := by rw [mul_pow (a * a : ℝ), ← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity)]
      _ ≤ _ := by gcongr
  have power : ((a + 1) * (a + 1) + 1) ^ a ≤ (a * a) ^ a * 2 ^ e := by exact_mod_cast power
  calc _ ≤ (a * a) ^ a * 2 ^ e * (4 * a * (a + 1)) := Nat.mul_le_mul power (by nlinarith)
    _ = _ := by ring

/-- **Lemma 15.2.** If the identity is large enough, the number of matrices of rank one exceeds the side of `Z ⊗ I` only
by a fixed power of `n`. -/
theorem matrix_product : ∃ c : ℕ, ∀ r : ℕ, ∀ᶠ m in atTop, ∀ᶠ n in atTop,
    ∀ (X Y N : Type) [Fintype X] [Fintype Y] [Fintype N] [DecidableEq N], Fintype.card X ≤ n ^ r → Fintype.card Y ≤ n ^ r →
      Fintype.card N = n ^ m → SpannedByRankOne X Y N (Fin (n ^ (r + m + c))) := by
  obtain ⟨e, loss⟩ := exists_constant_loss
  refine ⟨e + 3, fun r => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ r := ⟨_, rfl⟩
  have pos : 0 < a := ha ▸ Nat.two_pow_pos r
  obtain ⟨w, hw⟩ : ∃ w, (a + 1) * (a * a) ^ a = w := ⟨_, rfl⟩
  have loss := hw ▸ loss a pos
  filter_upwards [eventually_ge_atTop (2 * w)] with m hm
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (2 ^ (e + r) * (4 * a + 5) ^ 2 * 2)] with n two large
    X Y N _ _ _ _ hX hY hN
  obtain ⟨t, lower, upper⟩ : ∃ t, n ≤ 2 ^ t ∧ 2 ^ t ≤ 2 * n := ⟨Nat.log 2 n + 1, (Nat.lt_pow_succ_log_self one_lt_two n).le, by
    have := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    omega⟩
  have side : n ^ r ≤ (a + 1) ^ t :=
    calc _ ≤ (2 ^ t) ^ r := Nat.pow_le_pow_left lower r
      _ = a ^ t := by rw [ha, ← pow_mul, ← pow_mul, mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left a.le_succ t
  -- The identity matrix is cut into blocks of side `w ^ t`.
  have block : w ^ t ≤ n ^ m :=
    calc _ ≤ (2 ^ w) ^ t := Nat.pow_le_pow_left Nat.lt_two_pow_self.le t
      _ = (2 ^ t) ^ w := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (n ^ 2) ^ w := Nat.pow_le_pow_left (by nlinarith) w
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) hm
  have covered : n ^ m ≤ (n ^ m / w ^ t + 1) * w ^ t := by
    rw [mul_comm]
    exact (Nat.lt_mul_div_succ _ (by rw [← hw]; positivity)).le
  have waste : (n ^ m / w ^ t + 1) * w ^ t ≤ 2 * n ^ m := by
    have := Nat.div_mul_le_self (n ^ m) (w ^ t)
    rw [add_mul]
    omega
  have degree : 2 * (a + 1) * t + 1 ≤ (4 * a + 5) * n := by
    have := Nat.mul_le_mul_left (2 * (a + 1)) (Nat.lt_two_pow_self.le.trans upper)
    nlinarith
  refine ((SpannedByRankOne.of_power (Fin a) t).blocks (n ^ m / w ^ t + 1)).mono ?_ ?_ ?_ ?_ <;>
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, hw, hN]
  · exact hX.trans side
  · exact hY.trans side
  · exact covered
  · calc _ ≤ (2 ^ e * a * w) ^ t * ((4 * a + 5) * n * ((4 * a + 5) * n)) * (n ^ m / w ^ t + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left loss t) (Nat.mul_le_mul degree degree))
      _ = (2 ^ t) ^ (e + r) * ((4 * a + 5) * n) ^ 2 * ((n ^ m / w ^ t + 1) * w ^ t) := by
        rw [show (2 ^ t) ^ (e + r) = (2 ^ e * a) ^ t by rw [ha, ← pow_add, ← pow_mul, ← pow_mul, mul_comm], mul_pow _ w]
        ring
      _ ≤ (2 * n) ^ (e + r) * ((4 * a + 5) * n) ^ 2 * (2 * n ^ m) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left upper _)) waste
      _ = 2 ^ (e + r) * (4 * a + 5) ^ 2 * 2 * n ^ (r + m + e + 2) := by rw [mul_pow 2 n]; ring
      _ ≤ n * n ^ (r + m + e + 2) := Nat.mul_le_mul_right _ large
      _ = _ := by ring

end BeyondAlekhnovich
