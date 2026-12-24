import KeysThatCompose.Definitions
import Shared.Cryptography.Basic

/-!
# Levels of security that tolerate a polynomial loss

The shared library reasons about *standard* levels, at which the security parameter may be rescaled. The level
`AsLongAs` forbids just that. It shares the other properties, which are all that a reduction needs, and the proofs are
written for any level that has them.
-/

noncomputable section
namespace KeysThatCompose
open Cryptography Filter Shared

variable {P Q : ℕ → ℕ → ℝ → Prop} {δ δ' : ℕ → ℝ} {Hard : ℕ → ℕ → Prop}

class Robust (L : Level) : Prop where
  /-- A polynomial loss does no harm. -/
  of_reduces : ∀ {P Q}, L P → Reduces P Q → L Q
  /-- Two claims can be used together. -/
  and : ∀ {P Q}, L P → L Q → Monotonic P → Monotonic Q → L fun n S ε => P n S ε ∧ Q n S ε
  /-- Exponential security is enough. -/
  of_exponential : ∀ {P}, AtSize (2 ^ ·) P → Monotonic P → L P

/-- An assumption holds as long as it holds. -/
theorem AsLongAs.intro (h : ∀ᶠ n in atTop, ∀ S ≥ n, Hard n S → P n S (1 / S)) : AsLongAs Hard P :=
  ⟨1, one_pos, h.mono fun _ h S hS _ hard => h S hS (by rwa [pow_one] at hard)⟩

/-- An assumption may be replaced by one that implies it with a polynomial loss. -/
theorem AsLongAs.of_reduction {Hard' : ℕ → ℕ → Prop} {d : ℕ} (h : AsLongAs Hard P) (pos : 0 < d)
    (reduction : ∀ᶠ n in atTop, ∀ S ≥ n, Hard' n (S ^ d) → Hard n S) : AsLongAs Hard' P := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c * d, by positivity, ?_⟩
  filter_upwards [h, reduction] with n h reduction S hS small hard
  rw [pow_mul] at small hard
  exact h S hS ((Nat.le_self_pow pos.ne' _).trans small) (reduction _ (hS.le.trans (Nat.le_self_pow (by omega) S)) hard)

instance : Robust (AsLongAs Hard) where
  of_reduces := by
    rintro P Q ⟨c, pos, h⟩ ⟨d, reduces⟩
    refine ⟨(d + 1) * c, by positivity, ?_⟩
    filter_upwards [h, reduces, eventually_gt_atTop 0] with n h reduces large S hS small hard
    rw [pow_mul] at small hard
    refine reduces S _ (by omega) ?_ (h _ (hS.le.trans (Nat.le_self_pow d.succ_ne_zero S)) small hard)
    rw [max_eq_left hS]
    exact Nat.pow_le_pow_right (by omega) d.le_succ
  and := by
    rintro P Q ⟨c, hc, hP⟩ ⟨d, hd, hQ⟩ monoP monoQ
    refine ⟨c * d, by positivity, ?_⟩
    filter_upwards [hP, hQ, eventually_gt_atTop 0] with n hP hQ large S hS small hard
    have le {k : ℕ} (pos : k > 0) : S ≤ S ^ k := Nat.le_self_pow (by omega) S
    exact ⟨monoP.of_le (hP _ (hS.le.trans (le hd)) (by rwa [← pow_mul']) (by rwa [← pow_mul'])) (by omega) (le hd),
      monoQ.of_le (hQ _ (hS.le.trans (le hc)) (by rwa [← pow_mul]) (by rwa [← pow_mul])) (by omega) (le hc)⟩
  of_exponential h mono := by
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [h, eventually_gt_atTop 0] with n h large S hS small _
    exact mono.of_le h (by omega) (by rwa [pow_one] at small)

/-- If the assumption holds against every polynomial size, so does whatever holds as long as it does. -/
theorem AsLongAs.polynomially (h : AsLongAs Hard P) (mono : Monotonic P)
    (hard : ∀ c : ℕ, ∀ᶠ n in atTop, Hard n (n ^ c)) : Polynomially P := fun d => by
  obtain ⟨c, -, h⟩ := h
  have small : Polynomially fun n S _ => S ≤ 2 ^ n :=
    Level.of_exponential (.of_forall fun _ => le_rfl) fun _ _ _ _ _ h le _ => le.trans h
  filter_upwards [h, hard ((d + 1) * c), small ((d + 1) * c), eventually_gt_atTop 0] with n h hard small pos
  rw [pow_mul] at hard small
  exact mono.of_le (h _ (Nat.le_self_pow d.succ_ne_zero n) small hard) (Nat.pow_pos pos)
    (Nat.pow_le_pow_right pos d.le_succ)

namespace Robust
variable {L : Level} [Robust L]

theorem imp (h : L P) (hP : Monotonic P) (h' : ∀ᶠ n in atTop, ∀ S ε, P n S ε → Q n S ε) : L Q :=
  of_reduces h (.of_imp hP h')

/-! ## Errors

An error `δ n` is small at the level `L` if `L fun n _ ε => δ n ≤ ε`. -/

theorem of_le_inv_two_pow (h : ∀ᶠ n in atTop, δ n ≤ 1 / 2 ^ n) : L fun n _ ε => δ n ≤ ε :=
  of_exponential (h.mono fun _ h => by simpa using h) (monotonic_le δ)

theorem of_le_exp (d : ℕ) (pos : 0 < d) (h : ∀ᶠ n : ℕ in atTop, δ n ≤ Real.exp (-(n / d))) :
    L fun n _ ε => δ n ≤ ε := by
  refine of_reduces (of_le_inv_two_pow (.of_forall fun _ => le_rfl)) (.intro (monotonic_le _) (monotonic_le δ) d ?_)
  filter_upwards [h] with n h S _ small
  refine h.trans (le_of_pow_le_pow_left₀ pos.ne' (by positivity) ?_)
  calc Real.exp (-(n / d)) ^ d = 1 / Real.exp 1 ^ n := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, one_div, ← Real.exp_neg]
        congr 1
        field_simp
    _ ≤ 1 / 2 ^ n := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) n)
    _ ≤ (1 / S) ^ d := by rwa [one_div_pow]

theorem error_mul {m : ℕ → ℕ} (h : L fun n _ ε => δ n ≤ ε) (hm : PolyBounded m) (le : ∀ᶠ n in atTop, δ' n ≤ m n * δ n) :
    L fun n _ ε => δ' n ≤ ε :=
  of_reduces h (.linear (monotonic_le δ) (monotonic_le δ') hm hm hm
    (le.mono fun _ le _ _ _ h => le.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))))

theorem error_le (h : L fun n _ ε => δ n ≤ ε) (le : ∀ᶠ n in atTop, δ' n ≤ δ n) : L fun n _ ε => δ' n ≤ ε :=
  error_mul h (.const 1) (by simpa using le)

theorem error_add (h : L fun n _ ε => δ n ≤ ε) (h' : L fun n _ ε => δ' n ≤ ε) : L fun n _ ε => δ n + δ' n ≤ ε :=
  error_mul (δ := fun n => max (δ n) (δ' n))
    (imp (Robust.and h h' (monotonic_le δ) (monotonic_le δ')) (by monotonic) (.of_forall fun _ _ _ h => max_le h.1 h.2))
    (.const 2) (.of_forall fun n => by push_cast; linarith [le_max_left (δ n) (δ' n), le_max_right (δ n) (δ' n)])

end Robust
end KeysThatCompose
