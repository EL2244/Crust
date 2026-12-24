import Shared.Cryptography.Levels
import Shared.LinearAlgebra.Growth

/-! # Polynomial losses, advice and negligible functions -/

noncomputable section
namespace Cryptography
open Filter Shared

variable {P Q : ℕ → ℕ → ℝ → Prop} {a t m : ℕ → ℕ} {δ δ' : ℕ → ℝ}

/-- A reduction may assume that the size `S` exceeds any fixed polynomial. -/
theorem Reduces.intro_poly (hP : Monotonic P) (hQ : Monotonic Q) (ht : PolyBounded t) (c : ℕ)
    (h : ∀ᶠ n in atTop, ∀ S ≥ n, t n ≤ S → P n (S ^ c) (1 / (S : ℝ) ^ c) → Q n S (1 / S)) : Reduces P Q := by
  obtain ⟨d, hd⟩ := polyBounded_iff_eventually.1 ht
  refine .intro hP hQ ((d + 1) * c) ?_
  filter_upwards [h, hd, eventually_gt_atTop 0] with n h hd pos S hS secure
  have self : S ≤ S ^ (d + 1) := Nat.le_self_pow d.succ_ne_zero S
  refine hQ.of_le (h (S ^ (d + 1)) (hS.trans self) ?_ (by simpa [pow_mul] using secure)) (pos.trans_le hS) self
  exact hd.trans ((Nat.pow_le_pow_right pos d.le_succ).trans (Nat.pow_le_pow_left hS _))

/-- The common kind of reduction: it runs the attacker `a n` times, adds `t n` gates, and loses a factor `m n`. -/
theorem Reduces.linear (hP : Monotonic P) (hQ : Monotonic Q) (ha : PolyBounded a) (ht : PolyBounded t)
    (hm : PolyBounded m) (h : ∀ᶠ n in atTop, ∀ S, ∀ ε > 0, P n (a n * S + t n) ε → Q n S (m n * ε)) : Reduces P Q := by
  refine .intro_poly hP hQ ((ha.add ht).add hm) 2 ?_
  filter_upwards [h, eventually_gt_atTop 0] with n h pos S hS large secure
  have S0 : (0 : ℝ) < S := Nat.cast_pos.2 (pos.trans_le hS)
  have size : a n * S + t n ≤ S ^ 2 := calc
    _ ≤ (a n + t n) * S := by rw [add_mul]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
    _ ≤ S ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  refine hQ (h S _ (by positivity) (hP secure size le_rfl)) le_rfl ?_
  calc (m n : ℝ) * (1 / (S : ℝ) ^ 2) ≤ S * (1 / (S : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (by positivity)
    _ = 1 / S := by field_simp

/-- At each length, some choice of advice is the worst. -/
theorem exists_worst {I : ℕ → Type*} [∀ n, Nonempty (I n)] {P : ∀ n, I n → ℕ → ℝ → Prop}
    (hP : ∀ i : ∀ n, I n, Monotonic fun n => P n (i n)) :
    ∃ i : ∀ n, I n, Reduces (fun n => P n (i n)) fun n S ε => ∀ j, P n j S ε := by
  classical
  have worst (n : ℕ) : ∃ i, ∀ j, ∀ S > 0, ¬P n j S (1 / S) → ∃ S₀ > 0, S₀ ≤ S ∧ ¬P n i S₀ (1 / S₀) := by
    by_cases bad : ∃ S : ℕ, 0 < S ∧ ∃ j, ¬P n j S (1 / S)
    · obtain ⟨pos, i, hi⟩ := Nat.find_spec bad
      exact ⟨i, fun j S hS hj => ⟨_, pos, Nat.find_min' bad ⟨hS, j, hj⟩, hi⟩⟩
    · exact ⟨Classical.arbitrary _, fun j S hS hj => (bad ⟨S, hS, j, hj⟩).elim⟩
  choose i hi using worst
  refine ⟨i, 1, .of_forall fun n S T hS hT secure j => by_contra fun hj => ?_⟩
  obtain ⟨S₀, pos, le, fails⟩ := hi n j S hS hj
  exact fails ((hP i).of_le secure pos (le.trans ((le_max_left S n).trans (by simpa using hT))))

namespace Level
variable {L : Level} [L.IsStandard]

/-- A claim that holds along every sequence of choices holds for all choices at once. -/
theorem forall_of_seq {I : ℕ → Type*} [∀ n, Nonempty (I n)] {P : ∀ n, I n → ℕ → ℝ → Prop}
    (h : ∀ i : ∀ n, I n, L fun n => P n (i n)) (hP : ∀ i : ∀ n, I n, Monotonic fun n => P n (i n)) :
    L fun n S ε => ∀ i, P n i S ε :=
  let ⟨i, hi⟩ := exists_worst hP
  of_reduces (h i) hi

theorem of_subexponential (h : Subexponentially P) (hP : Monotonic P) : L P := by
  obtain ⟨q, hq⟩ := (subexponentially_iff hP).1 h
  obtain ⟨n₀, hq⟩ := eventually_atTop.1 hq
  have root (n : ℕ) : ∃ k : ℕ, k ^ (q + 1) ≤ n ∧ n < (k + 1) ^ (q + 1) := by
    induction n with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨k, le, lt⟩ := ih
      rcases (Nat.succ_le_of_lt lt).lt_or_eq with lt | eq
      · exact ⟨k, by omega, lt⟩
      · exact ⟨k + 1, eq.ge, eq.trans_lt (Nat.pow_lt_pow_left (by omega) q.succ_ne_zero)⟩
  choose k below above using root
  have two : ∀ᶠ n in atTop, 2 ≤ k n := (eventually_ge_atTop (2 ^ (q + 1))).mono fun n hn =>
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_left q.succ_ne_zero).1 (hn.trans_lt (above n)))
  have mono : Monotonic fun m S ε => ∀ n ≥ n₀, m ^ q ≤ n → P n S ε := fun _ _ _ _ _ h hS hε n h₁ h₂ => hP (h n h₁ h₂) hS hε
  refine imp (comp (k := k) (c := 2 * (q + 1)) (of_exponential (.of_forall fun m n hn => hq n hn m) mono) mono ?_)
    (mono.comp k) ?_
  · refine two.mono fun n hn => (above n).le.trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) _
  · filter_upwards [two, eventually_ge_atTop n₀] with n two hn S ε h
    exact h n hn ((Nat.pow_le_pow_right (by omega) q.le_succ).trans (below n))

/-! ## Errors

An error `δ n` is small at the level `L` if `L fun n _ ε => δ n ≤ ε`. -/

theorem of_le_exp {γ : ℝ} (hγ : 0 < γ) (h : ∀ᶠ n : ℕ in atTop, δ n ≤ Real.exp (-(n : ℝ) ^ γ)) :
    L fun n _ ε => δ n ≤ ε := by
  refine of_subexponential ⟨γ, hγ, h.mono fun n h => h.trans ?_⟩ (monotonic_le δ)
  rw [Real.exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc ((2 ^ ⌊(n : ℝ) ^ γ⌋₊ : ℕ) : ℝ) ≤ Real.exp 1 ^ ⌊(n : ℝ) ^ γ⌋₊ := by
        push_cast
        exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, mul_one]
      exact Real.exp_le_exp.2 (Nat.floor_le (by positivity))

theorem error_mul (h : L fun n _ ε => δ n ≤ ε) (hm : PolyBounded m) (le : ∀ᶠ n in atTop, δ' n ≤ m n * δ n) :
    L fun n _ ε => δ' n ≤ ε :=
  of_reduces h (.linear (monotonic_le δ) (monotonic_le δ') hm hm hm
    (le.mono fun _ le _ _ _ h => le.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))))

theorem error_le (h : L fun n _ ε => δ n ≤ ε) (le : ∀ᶠ n in atTop, δ' n ≤ δ n) : L fun n _ ε => δ' n ≤ ε :=
  error_mul h (.const 1) (by simpa using le)

theorem error_add (h : L fun n _ ε => δ n ≤ ε) (h' : L fun n _ ε => δ' n ≤ ε) : L fun n _ ε => δ n + δ' n ≤ ε :=
  of_reduces (Level.and h h' (monotonic_le δ) (monotonic_le δ'))
    (.linear ((monotonic_le δ).and (monotonic_le δ')) (monotonic_le _) (.const 1) (.const 0) (.const 2)
      (.of_forall fun _ _ _ _ h => by push_cast; linarith [h.1, h.2]))

end Level

/-! ## Negligible functions -/

theorem negligible_iff : Negligible δ ↔ Polynomially fun n _ ε => |δ n| ≤ ε := by
  simp only [negligible_def, Polynomially, AtSize, Nat.cast_pow]

namespace Negligible

theorem polynomially (h : Negligible δ) : Polynomially fun n _ ε => δ n ≤ ε :=
  Level.error_le (negligible_iff.1 h) (.of_forall fun _ => le_abs_self _)

theorem of_le (h : Negligible δ) (le : ∀ᶠ n in atTop, |δ' n| ≤ δ n) : Negligible δ' :=
  negligible_iff.2 (Level.error_le h.polynomially le)

theorem add (h : Negligible δ) (h' : Negligible δ') : Negligible fun n => δ n + δ' n :=
  Asymptotics.SuperpolynomialDecay.add h h'

theorem poly_mul (h : Negligible δ) (hm : PolyBounded m) : Negligible fun n => m n * δ n :=
  negligible_iff.2 (Level.error_mul (negligible_iff.1 h) hm (.of_forall fun _ => by simp [abs_mul]))

theorem comp (h : Negligible δ) {k : ℕ → ℕ} {c : ℕ} (large : ∀ᶠ n in atTop, n ≤ k n ^ c) : Negligible fun n => δ (k n) :=
  negligible_iff.2 (Level.comp (negligible_iff.1 h) (monotonic_le _) large)

theorem inv_two_pow : Negligible fun n => 1 / 2 ^ n :=
  negligible_iff.2 (Level.of_le_inv_two_pow (.of_forall fun _ => (abs_of_nonneg (by positivity)).le))

theorem zero : Negligible fun _ => 0 := Asymptotics.superpolynomialDecay_zero _ _

theorem exp_neg_rpow {γ : ℝ} (hγ : 0 < γ) : Negligible fun n => Real.exp (-(n : ℝ) ^ γ) :=
  negligible_iff.2 (Level.of_le_exp hγ (.of_forall fun _ => (abs_of_pos (Real.exp_pos _)).le))

end Negligible
end Cryptography
