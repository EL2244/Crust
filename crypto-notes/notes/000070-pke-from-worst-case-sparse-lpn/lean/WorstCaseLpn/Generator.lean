import WorstCaseLpn.Generator.Construction
import WorstCaseLpn.HardMatrix

/-! # A generator without noise (Section 10.2)

`Generator/Construction` builds the generator from a hard matrix. This file chooses the numbers. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Filter

variable {β : ℝ}

/-- With `T ^ a` unknowns, `T ^ (a + 2)` rows are at least twice the length of the seed. One factor `T` pays for the `ν` copies,
and the other for the `h` secrets of a copy. -/
theorem Generator.stretches {T a ν h : ℕ} (pos : 0 < T) (copies : ν ≤ 2 * T) (secrets : 8 * h ≤ T) :
    2 * (ν * (h * (T ^ a + 1))) ≤ T ^ (a + 2) :=
  calc _ ≤ 2 * (2 * T * (h * (T ^ a + T ^ a))) := by gcongr; exact Nat.one_le_pow a T pos
    _ = 8 * h * T ^ (a + 1) := by ring
    _ ≤ T * T ^ (a + 1) := Nat.mul_le_mul_right _ secrets
    _ = _ := by ring

/-- A hard matrix gives a generator of size `T ^ c`. It has `E + O(log T)` copies, each with `O(log T)` secrets. -/
theorem Generator.at_scale (k a : ℕ) (β0 : 0 < β) (β1 : β ≤ 1) : ∃ c, ∀ᶠ T : ℕ in atTop, ∀ S,
    HardMatrix k (T ^ a) (Fin (T ^ (a + 2))) β (S + T ^ c) (1 / (Nat.log 2 T : ℝ) ^ 2) →
    ∀ E ≤ T, 2 ^ (c * E) ≤ S → ∃ l > 0, 2 * l ≤ T ^ c ∧ HasGenerator l (T ^ c) (2 ^ E) (1 / 2 ^ E) := by
  obtain ⟨C, hC⟩ := exists_nat_gt (8 * (2 * a + 8) / β ^ 2)
  have C0 : 0 < C := Nat.cast_pos.1 (hC.trans' (by positivity))
  rw [div_lt_iff₀ (by positivity)] at hC
  obtain ⟨b, hb⟩ : ∃ b, b = a * k + (a + 2) + C := ⟨_, rfl⟩
  have slow (A : ℕ) : ∀ᶠ T : ℕ in atTop, A ≤ Nat.log 2 T ∧ A * Nat.log 2 T + 3 ≤ T := by growth
  refine ⟨10 * b + 42, ?_⟩
  filter_upwards [slow (8 * C), slow (2 * a + 4), eventually_ge_atTop k] with T ⟨large, secrets⟩ ⟨_, short⟩ terms S hard E hE hS
  have lower : 2 ^ Nat.log 2 T ≤ T := Nat.pow_log_le_self 2 (by omega)
  have upper : T ≤ 2 ^ (2 * Nat.log 2 T) :=
    (Nat.lt_pow_succ_log_self one_lt_two T).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  generalize Nat.log 2 T = z at *
  have z0 : 0 < z := by omega
  have power {i j : ℕ} (h : i ≤ j) : T ^ i ≤ T ^ j := Nat.pow_le_pow_right (by omega) h
  have copies : E + (2 * a + 4) * z + 3 ≤ 2 * T := by omega
  have rows := Generator.stretches (a := a) (h := C * z) (by omega) copies (by linarith)
  have twice : 2 * T ≤ T ^ b := le_trans (by rw [sq]; gcongr; omega) (power (i := 2) (by omega))
  refine ⟨_, by positivity, rows.trans (power (by omega)), .mono ?_ ((pow_mul T b 10).ge.trans (power (by omega))) le_rfl le_rfl⟩
  refine Generator.sum_of_copies ((hard.rows (by simpa using rows)).mono ?size le_rfl) β0.le β1 ?fits
    (rows.trans ((Nat.pow_le_pow_left upper _).trans_eq (by ring))) ?secrets ?advantage rfl (copies.trans twice) rfl
  case size =>
    exact Nat.add_le_add ((Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right E (by omega))).trans hS)
      ((pow_mul T b 8).ge.trans (power (by omega)))
  case fits =>
    exact ⟨by omega, by omega, power (by omega), rows.trans (power (by omega)), (pow_mul T a k).ge.trans (power (by omega)),
      (pow_mul' 2 C z).trans_le ((Nat.pow_le_pow_left lower C).trans (power (by omega)))⟩
  case secrets =>
    have one : (1 : ℝ) ≤ z := Nat.one_le_cast.2 z0
    push_cast
    linarith [mul_le_mul_of_nonneg_right hC.le z.cast_nonneg]
  case advantage =>
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast show C * z * 8 ≤ 1 * z ^ 2 by linarith [Nat.mul_le_mul_right z large]

/-- **Lemma 10.3.** The assumption gives a generator of size `T ^ c` that doubles its seed, with any level of security
`E ≤ T` that the attackers' size allows. -/
theorem gives_generator {P : SparseLPN} (bias : P.HasBias β) (stretch : 1 < P.σ) :
    ∃ c, P.Gives fun T S => ∀ E ≤ T, 2 ^ (c * E) ≤ S → ∃ l > 0, 2 * l ≤ T ^ c ∧ HasGenerator l (T ^ c) (2 ^ E) (1 / 2 ^ E) := by
  obtain ⟨a, long⟩ := exists_nat_gt (2 / (P.σ - 1))
  rw [div_lt_iff₀ (by linarith)] at long
  obtain ⟨c, construction⟩ := Generator.at_scale P.k a bias.pos bias.le_one
  exact ⟨c, (bias.gives_hardMatrix (a := a) (b := a + 2) (by push_cast; linarith)).reduce c construction⟩

end WorstCaseLpn
