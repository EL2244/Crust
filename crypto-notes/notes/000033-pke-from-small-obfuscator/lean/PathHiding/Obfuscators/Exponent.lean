import PathHiding.Definitions.Obfuscators
import Shared.Complexity.Machines.Time
import Shared.Cryptography.Efficient

/-!
# SXiO is a compressing obfuscator

Suppose that the work is `2 ^ (γ l)` times a polynomial in `s`. If `l` is a large multiple of `log s`, then the polynomial
is a small power of `2 ^ l`, and the work is below any power `δ > γ` of the length of the truth table.
-/

noncomputable section
namespace PathHiding
open Complexity Cryptography Filter

/-- The definition of SXiO, for a given exponent `γ` that need not be below 1. -/
def ObfuscatorWithExponent (γ : ℝ) (L : Level) : Prop :=
  ∃ (c : ℕ) (O : ∀ l s, CircuitObfuscator l s),
    PolyTimeIn (fun p : ℕ × ℕ => 2 ^ p.1) (fun p => O p.1 p.2) ∧
      (∀ l s, (O l s).work ≤ (2 : ℝ) ^ (γ * l) * (l + s + 2) ^ c ∧ (O l s).Correct) ∧
      ∀ k, L fun s S ε => ∀ l ≤ k * Nat.log 2 s, (O l s).Hides S ε

/-- With logarithmically many inputs, a polynomial in `l` and `s` is a polynomial in `s`. -/
theorem eventually_inputs_le (k : ℕ) : ∀ᶠ s in atTop, ∀ l ≤ k * Nat.log 2 s + k, l + s + 2 ≤ s ^ 2 := by
  filter_upwards [eventually_exists_log 2 (k + 1), eventually_ge_atTop 3] with s ⟨u, large, upper, lower⟩ three l hl
  have log : Nat.log 2 s ≤ u := (Nat.log_mono_right upper).trans (Nat.log_pow one_lt_two u).le
  have := Nat.mul_le_mul_left k log
  have := (Nat.succ_mul k u).ge.trans (Nat.mul_le_mul_right u large)
  have := Nat.mul_le_mul_right s three
  rw [sq] at lower ⊢
  omega

/-- If `l` is `k` times the length `u` of `s`, then a fixed power of `s` is absorbed by raising the exponent. -/
private theorem absorb {γ δ : ℝ} {s u k c : ℕ} (length : s ≤ 2 ^ u) (hk : c ≤ k * (δ - γ)) :
    (2 : ℝ) ^ (γ * (k * u : ℕ)) * (s ^ c : ℕ) ≤ ((2 : ℝ) ^ (k * u)) ^ δ := calc
  _ ≤ (2 : ℝ) ^ (γ * (k * u : ℕ)) * (2 : ℝ) ^ ((u * c : ℕ) : ℝ) := by
    norm_cast
    rw [pow_mul]
    gcongr
  _ ≤ _ := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_natCast 2 (k * u), ← Real.rpow_mul zero_le_two]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    push_cast
    linarith [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg u)]

namespace ObfuscatorWithExponent
variable {γ δ : ℝ} {L : Level} [L.IsStandard]

/-- For every `δ > γ` the work can be brought below `T ^ δ / s`. -/
theorem withWork (h : ObfuscatorWithExponent γ L) (lt : γ < δ) {W : ℝ → ℝ → ℝ}
    (hW : ∀ s ≥ 1, ∀ T ≥ 0, T ^ δ / s ≤ W s T) : ObfuscatorWithWork W L := by
  obtain ⟨c, O, time, good, secure⟩ := h
  obtain ⟨k, hk⟩ := exists_nat_ge ((2 * c + 1 : ℕ) / (δ - γ))
  have inputs : PTime enc fun s => k * (Nat.log 2 s + 1) := .mulNat (.const k) (PTime.log (.const 2) .self).succ
  have table : PBound enc fun s => 2 ^ (k * (Nat.log 2 s + 1)) :=
    (((PTime.self.pbound.pow k).add (.const k)).mul (.const (2 ^ k))).of_le fun s =>
      (pow_add 2 (k * Nat.log 2 s) k).trans_le (Nat.mul_le_mul_right _ (two_pow_mul_log_le k s))
  refine ⟨k, fun s => k * (Nat.log 2 s + 1), fun s => .pure (O _ s), inputs.polyTime, fun _ => le_rfl,
    samplable_iff.2 (.pure (time.ptime (x := fun s => (k * (Nat.log 2 s + 1), s)) (inputs.pair .self) table)),
    Level.imp (secure (2 * k)) (fun _ _ _ _ _ h hS hε l hl c c' same => (h l hl c c' same).mono hS hε) ?_⟩
  filter_upwards [eventually_inputs_le k, eventually_ge_atTop 2] with s few two S ε hides
  have log := Nat.mul_le_mul_left k (Nat.log_pos one_lt_two two)
  replace hides := hides (k * (Nat.log 2 s + 1)) (by rw [mul_assoc, mul_add]; omega)
  refine (ite_eq_right (not_not.2 ⟨?_, (good _ s).2, hides⟩)).trans_le (hides 0 0 rfl).nonneg
  have one : (1 : ℝ) ≤ s := by exact_mod_cast one_le_two.trans two
  refine le_trans ((le_div_iff₀ (by linarith)).2 ?_) (hW s one _ (by positivity))
  refine le_trans ?_ (absorb (Nat.lt_pow_succ_log_self one_lt_two s).le ((div_le_iff₀ (sub_pos.2 lt)).1 hk))
  refine (mul_le_mul_of_nonneg_right (good _ s).1 s.cast_nonneg).trans ?_
  rw [mul_assoc, pow_succ, pow_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast Nat.mul_le_mul_right s (Nat.pow_le_pow_left (few (k * (Nat.log 2 s + 1)) le_rfl) c)

theorem withPower (h : ObfuscatorWithExponent γ L) (lt : γ < δ) : ObfuscatorWithWork (fun _ T => T ^ δ) L :=
  h.withWork lt fun _ hs _ hT => div_le_self (Real.rpow_nonneg hT δ) hs

end ObfuscatorWithExponent

/-- **SXiO is a special case** of a compressing obfuscator. -/
theorem SXiOExists.compressingObfuscatorExists {L : Level} [L.IsStandard] : SXiOExists L → CompressingObfuscatorExists L
  | ⟨_, lt, h⟩ => ObfuscatorWithExponent.withWork h lt fun _ _ _ _ => by rw [Real.rpow_one]

end PathHiding
