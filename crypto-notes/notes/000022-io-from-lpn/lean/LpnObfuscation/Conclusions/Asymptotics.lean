import LpnObfuscation.General.Attackers
import LpnObfuscation.General.RunningTime
import LpnObfuscation.Parameters.Growth
import Shared.Complexity.PolyTime.Bridge

/-! # From parameters that meet the demands to the conclusions -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography Filter

variable {V : Attackers} {G : GateSet} {κ c₀ loss : ℕ} {T : ℕ → ℕ} {P : ℕ → Parameters}

/-- Parameters are affordable in time `2 ^ O(g)` if their tables have `O(g + log (input))` coordinates. -/
theorem Affordable.of_le {α : Type} [Coded α] {P : α → Parameters} (g size : α → ℕ) (c : ℕ)
    (computable : PTime enc fun a => ((P a).W, (P a).j, (P a).m)) (hg : PTime enc g) (short : ∀ a, size a ≤ codeLength a)
    (few : ∀ a, (P a).coordinates κ ≤ c * (g a + ((size a).log2 + 1))) : Affordable κ (2 ^ g ·) P := by
  refine ⟨computable.polyTime, constructible_two_pow hg.polyTime, 3 * c, fun a => ?_⟩
  have := Nat.two_pow_pos (g a)
  have : 2 ^ (size a).log2 ≤ codeLength a + 1 := by
    rcases eq_or_ne (size a) 0 with h | h
    · simp [h]
    · exact (Nat.log2_self_le h).trans ((short a).trans (Nat.le_succ _))
  calc _ ≤ 2 ^ (c * (g a + ((size a).log2 + 1))) := two_pow_le (few a)
    _ = (2 ^ g a * 2 ^ (size a).log2 * 2) ^ c := by rw [pow_mul', pow_add, pow_succ, mul_assoc]
    _ ≤ _ := by rw [pow_mul, pow_three']; gcongr <;> omega

theorem le_codeLength (n : ℕ) : n ≤ codeLength n := by rw [codeLength_eq, size_enc_nat]; omega

theorem Parameters.Meets.le_two_pow {P : Parameters} {β : ℕ} (h : P.Meets G κ (loss * β)) (pos : 0 < loss) : β ≤ 2 ^ P.m :=
  (Nat.le_mul_of_pos_left β pos).trans h.level

theorem inv_two_pow_le_inv {S β : ℕ} (pos : 0 < S) (le : S ≤ 2 ^ β) : (1 / 2 ^ β : ℝ) ≤ 1 / S :=
  one_div_le_one_div_of_le (by exact_mod_cast pos) (by exact_mod_cast le)

theorem Attackers.goodSetup_of_level {l t S β N : ℕ} {O : SetupObfuscator l t} {H : ℕ → Prop}
    (h : ((unif _).pr fun w => ¬((O.given w).Correct 0 ∧ ∀ β, H β → V.Hides (O.given w) (2 ^ β) (1 / 2 ^ β))) ≤ 1 / 2 ^ N)
    (holds : H β) (pos : 0 < S) (le : S ≤ 2 ^ β) (rare : β ≤ N) : V.GoodSetup O S (1 / S) :=
  le_trans (Law.pr_mono _ fun _ => mt fun good =>
      ⟨good.1, fun C C' same => (good.2 β holds C C' same).mono le (inv_two_pow_le_inv pos le)⟩)
    (h.trans (inv_two_pow_le_inv pos (le.trans (two_pow_le rare))))

namespace Construction

/-- Obfuscation of circuits of size `n` needs the demands at a level linear in `n`. -/
theorem obfuscation (K : Construction V G κ c₀ loss) (affordable : Affordable κ T P)
    (met : ∀ᶠ n in atTop, (P n).Valid c₀ ∧ (P n).Meets G κ (loss * (n + n + (P n).coordinates κ))) : V.Obfuscation T where
  withSetup := by
    have size : PolyTime fun n : ℕ => n := PTime.polyTime (by ptime)
    obtain ⟨O, runs, good⟩ := K.withSetup affordable size size
    refine ⟨O, runs, (met.and (eventually_gt_atTop 0)).mono fun n ⟨⟨valid, meets⟩, pos⟩ => ?_⟩
    have := meets.le_two_pow K.loss_pos
    exact V.goodSetup_of_level (good n valid pos (by omega) (by omega)) meets (Nat.two_pow_pos n) le_rfl (by omega)
  withoutSetup := by
    obtain ⟨O, given, runs, good⟩ := K.plain affordable
    exact ⟨O, given, runs, (met.and (eventually_gt_atTop 0)).mono fun n ⟨⟨valid, meets⟩, pos⟩ => by
      simpa using good n pos valid n meets⟩

/-- One polynomial-time scheme is secure at every size for which the demands are met. -/
theorem exists_encryption (K : Construction V G κ c₀ loss) (affordable : Affordable κ (fun _ => 1) P) :
    ∃ (p s c : ℕ → ℕ) (E : ∀ n, Encryption (Str (p n)) (Str (s n)) F2 (Str (c n))), Encryption.IsEfficient E ∧
      ∀ S β : ℕ → ℕ, (∀ᶠ n in atTop, 0 < S n ∧ S n ≤ 2 ^ β n) →
        (∀ᶠ n in atTop, (P n).Valid c₀ ∧ (P n).Meets G κ (loss * (β n + (P n).coordinates κ))) →
        AtSize S fun n S ε => (E n).CorrectForMostKeys ε ∧ V.CCA (E n) S ε := by
  obtain ⟨p, s, c, E, runs, good⟩ := K.encryption affordable
  refine ⟨p, s, c, E, runs.isEfficient, fun S β size met => (size.and met).mono fun n ⟨⟨pos, le⟩, valid, meets⟩ => ?_⟩
  have := meets.le_two_pow K.loss_pos
  exact ⟨le_trans (good n valid).1 (inv_two_pow_le_inv pos (le.trans (two_pow_le (by omega)))),
    ((good n valid).2 _ meets).mono le (inv_two_pow_le_inv pos le)⟩

theorem encryption_at_level (K : Construction V G κ c₀ loss) (affordable : Affordable κ (fun _ => 1) P) {β : ℕ → ℕ}
    (met : ∀ᶠ n in atTop, (P n).Valid c₀ ∧ (P n).Meets G κ (loss * (β n + (P n).coordinates κ))) :
    V.Encryption (AtSize (2 ^ β ·)) :=
  let ⟨p, s, c, E, efficient, secure⟩ := K.exists_encryption affordable
  ⟨p, s, c, E, efficient, secure _ β (.of_forall fun _ => ⟨Nat.two_pow_pos _, le_rfl⟩) met⟩

end Construction

/-- Taking the square root of a subexponential level leaves room for any polynomial loss. -/
theorem eventually_sqrt_level {r : ℕ} (hr : 1 ≤ r) (c k e : ℕ) :
    ∀ᶠ ζ : ℕ in atTop, c * (2 ^ (ζ / (2 * r)) + k * ζ ^ e) ≤ 2 ^ (ζ / r) := by
  have pos : 0 < 2 * r := by omega
  have small (s : ℕ) (hs : 0 < s) : ∀ᶠ ζ : ℕ in atTop, c * (1 + k * ζ ^ e) ≤ 2 ^ (ζ / s) := by
    obtain ⟨N, h⟩ := eventually_atTop.1 (eventually_le_two_pow fun m => c * (1 + k * (s * (m + 1)) ^ e))
    filter_upwards [eventually_ge_atTop (N * s)] with ζ hζ
    have below := (Nat.lt_mul_div_succ ζ hs).le
    exact le_trans (by gcongr) (h (ζ / s) ((Nat.le_div_iff_mul_le hs).2 hζ))
  filter_upwards [small _ pos] with ζ small
  calc _ ≤ c * (2 ^ (ζ / (2 * r)) + k * ζ ^ e * 2 ^ (ζ / (2 * r))) :=
        Nat.mul_le_mul_left c (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) _)
    _ = c * (1 + k * ζ ^ e) * 2 ^ (ζ / (2 * r)) := by ring
    _ ≤ 2 ^ (ζ / (2 * r)) * 2 ^ (ζ / (2 * r)) := Nat.mul_le_mul_right _ small
    _ ≤ 2 ^ (ζ / r) := by rw [← pow_add, mul_comm 2 r, ← Nat.div_div_eq_div_mul]; exact two_pow_le (by omega)

/-- With hardness at the level `2 ^ (z / r)`, the scale `2 r (log n + 1)` reaches the level `n ^ 2`. -/
theorem sq_le_level {r : ℕ} (hr : 1 ≤ r) (n : ℕ) : n ^ 2 ≤ 2 ^ (2 * r * (n.log2 + 1) / r) := by
  rw [show 2 * r * (n.log2 + 1) = (n.log2 + 1) * 2 * r by ring, Nat.mul_div_cancel _ hr, pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_log2_self.le 2

theorem tendsto_scale {k : ℕ} (hk : 0 < k) : Tendsto (fun n : ℕ => k * (n.log2 + 1)) atTop atTop := by growth

end LpnObfuscation
