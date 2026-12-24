import Mathlib
import Superquadratic.Definitions.Cylinder
/-!
# Sufficiently large b

As in Section 7.1, estimates are made for a constant κ ≥ 88 that is divisible by 8 and for all sufficiently large b. This
is written `for_large_b …`. Nearly every estimate comes down to `polylog_le_r`.
-/
namespace Superquadratic
open Filter

/-- For every κ ≥ 88 that is divisible by 8, and for all b beyond a bound that may depend on κ. -/
def large : Filter Parameters := ⨆ (κ) (_ : 88 ≤ κ) (_ : 8 ∣ κ), map (Parameters.mk κ) atTop

@[inherit_doc large] scoped notation "for_large_b " Q:0 => Filter.Eventually (fun _ : Parameters => Q) large

theorem eventually_large {Q : Parameters → Prop} :
    (∀ᶠ P in large, Q P) ↔ ∀ κ, 88 ≤ κ → 8 ∣ κ → ∀ᶠ b in atTop, Q ⟨κ, b⟩ := by
  simp only [large, eventually_iSup, eventually_map]

theorem large_κ : for_large_b 88 ≤ κ ∧ 8 ∣ κ := eventually_large.2 fun _ ge dvd => .of_forall fun _ => ⟨ge, dvd⟩

/-- An exponential outgrows a polynomial. -/
theorem eventually_mul_pow_le_two_pow (C d : ℕ) : ∀ᶠ n : ℕ in atTop, C * n ^ d ≤ 2 ^ n := by
  filter_upwards [((isLittleO_pow_const_const_pow_of_one_lt d one_lt_two).const_mul_left (C : ℝ)).eventuallyLE] with n h
  exact_mod_cast h

/-- A constant times a fixed power of μ is at most r. A constant is anything that does not depend on b. -/
theorem polylog_le_r (C : Parameters → ℕ) (d : ℕ) (constant : ∀ κ b, C ⟨κ, b⟩ = C ⟨κ, 0⟩ := by intros; rfl) :
    ∀ᶠ P : Parameters in large, C P * μ ^ d ≤ r :=
  eventually_large.2 fun κ _ _ => (eventually_mul_pow_le_two_pow (C ⟨κ, 0⟩ * (2 * κ) ^ d) d).mono fun b h =>
    calc C ⟨κ, b⟩ * (2 * b * κ) ^ d = C ⟨κ, 0⟩ * (2 * κ) ^ d * b ^ d := by
          rw [constant, mul_right_comm 2 b κ, mul_pow, mul_assoc]
      _ ≤ 2 ^ b := h

theorem constant_le_r (C : Parameters → ℕ) (constant : ∀ κ b, C ⟨κ, b⟩ = C ⟨κ, 0⟩ := by intros; rfl) :
    ∀ᶠ P : Parameters in large, C P ≤ r := by
  simpa using polylog_le_r C 0 constant

theorem large_μ_pos : for_large_b 0 < μ :=
  eventually_large.2 fun κ _ _ => (eventually_ge_atTop 1).mono fun b _ =>
    show 0 < 2 * b * κ from Nat.mul_pos (by omega) (by omega)

variable [Parameters]

theorem r_pos : 0 < r := Nat.two_pow_pos _
theorem u_pos : 0 < u := Nat.pow_pos r_pos
theorem m_pos : 0 < m := Nat.two_pow_pos _
theorem N_pos : 0 < N := Nat.pow_pos m_pos
theorem u_eq : u = r * r := pow_two r
theorem r_le_u : r ≤ u := u_eq ▸ Nat.le_mul_self r
theorem m_eq : m = u ^ κ := by simp only [m, u, r, μ, ← pow_mul]; ring_nf
theorem N_eq : N = u ^ (7 * κ) := by rw [N, m_eq, ← pow_mul, mul_comm]
theorem N_eq_two_pow : N = 2 ^ (7 * μ) := by rw [N, m, ← pow_mul, mul_comm]

theorem card_index : Fintype.card Index = m := by simp [m]
theorem card_address : Fintype.card Address = N := by simp [N_eq_two_pow]
theorem card_word : Fintype.card Word = N ^ 3 := by simp [N_eq_two_pow, ← pow_mul]; omega

end Superquadratic
