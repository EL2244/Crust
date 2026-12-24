import BlockCiphers.SchemeSecurity.Background.Arithmetic.ComparingSecurityLevels
import BlockCiphers.SchemeSecurity.Encryption.ExponentialTimeBounds
import BlockCiphers.SchemeSecurity.Encryption.ExponentialTimePrimitives
import ThreeXors.Compression.Decoding.CubicProgramSizeBound
import ThreeXors.Compression.RunningTime.ComputedEncodingTables
import Foundations.Prob.Independent
import Foundations.Prob.Products
import Foundations.Prob.SharedCirc

/-! `BlocksInTimeAt p ℓ β` says that noise systems with saving ℓ and security 2^(n^β) are computed in time 2^O(n)
from almost every random string. For β > 1, `BlocksInTimeAt.tablesInTimeAt` derives compression of tables
(`TablesInTimeAt`) with parameters 30(p+1), ℓ − 30(p+1) and any β' < β. -/

open scoped Classical

section
noncomputable section

namespace Pke.IndependentFactors

open Filter Notions

variable {β β' : ℝ} {p ℓ : ℕ → ℕ}

/-- A multiple of `p + 1` is absorbed by the saving. -/
theorem Saves.sub (h : Saves p ℓ) (c : ℕ) : Saves (fun n => c * (p n + 1)) fun n => ℓ n - c * (p n + 1) := fun k => by
  filter_upwards [h (k * (c + 1) + c), tendsto_log2.eventually_ge_atTop 1] with n saving log
  have one : c * (p n + 1) ≤ c * (p n + n.log2) := by gcongr
  have : k * (c * (p n + 1) + n.log2) ≤ k * ((c + 1) * (p n + n.log2)) :=
    Nat.mul_le_mul_left k (by rw [add_one_mul]; omega)
  rw [add_mul, mul_assoc] at saving
  omega

end Pke.IndependentFactors
end
end

section
noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.IndependentFactors

open Filter Notions Pke.Keys Unif BiasedNoise

/-- Block systems computed in time `2 ^ O(n)` from those strings of `w n` bits that pass a test `Q`. Except for
a fraction `1 / S`, the strings pass the test and yield systems with the saving `ℓ` that are secure at the
level `S = 2 ^ n ^ β`. -/
def BlocksInTimeAt (p ℓ : ℕ → ℕ) (β : ℝ) : Prop :=
  ∃ (w : ℕ → ℕ) (Q : (Σ n, V (w n)) → Prop) (X : {a // Q a} → Type) (_ : ∀ a, Fintype (X a))
    (_ : ∀ a, DecidableEq (X a)) (_ : ∀ a, Coded (X a)) (d σ Z : {a // Q a} → ℕ)
    (C : ∀ a, BlockSystem (X a) (p a.1.1) (d a) (σ a) (Z a)) (_ : ∀ a, BlockCodes (C a)),
    Saves p ℓ ∧ PTime (budget id) w ∧ PTime (budget id) (fun n => 2 ^ p n) ∧
    PDec (ext (budget id) fun n => V (w n)) Q ∧ UBlockSystem (sub (ext (budget id) fun n => V (w n)) Q) C ∧
    ∀ᶠ n in atTop, ((unif (V (w n))).pr fun y => ¬∃ h : Q ⟨n, y⟩, let a : {a // Q a} := ⟨⟨n, y⟩, h⟩
      (C a).Secure (level β n) (1 / level β n) ∧ 0 < σ a ∧ σ a * d a * 2 ^ ℓ n ≤ 2 ^ Fintype.card (X a)) ≤
      1 / level β n

end Pke.IndependentFactors
end
end

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.IndependentFactors

open Filter Unif

instance : LinearBits Unit := { bit_add := fun i => i.elim, surj := fun _ => ⟨(), funext fun i => i.elim⟩ }

theorem BlocksInTimeAt.tablesInTimeAt {p ℓ : ℕ → ℕ} {β β' : ℝ} (h : BlocksInTimeAt p ℓ β) (one : 1 < β) (lt : β' < β) :
    TablesInTimeAt (fun n => 30 * (p n + 1)) (fun n => ℓ n - 30 * (p n + 1)) β' := by
  obtain ⟨w, Q, X, _, _, _, d, σ, Z, C, _, saves, hw, hp, hQ, blocks, good⟩ := h
  obtain ⟨r, r', c, n₁, n₂, D, χ, chart, hc, hD⟩ := blocks.exists_chart
  obtain ⟨k, loss⟩ := exists_le_two_pow hw (((PBound.const 7).mul blocks.points).add hc)
  refine ⟨w, Q, n₁, n₂, D, _, ⟨_⟩, ⟨_⟩, ⟨_⟩, ⟨_⟩, ⟨_⟩, fun a => (χ a).tables, saves.sub 30, hw,
    PTime.two_pow_mul ((hp.mulNat (.const 2)).congr fun _ => pow_succ ..) 30, hQ, chart.uTables blocks, ?_⟩
  filter_upwards [good, saves 30, tendsto_log2.eventually_ge_atTop 1, eventually_gt_atTop 0,
    eventually_pow_mul_le_level one lt 1 k] with n good saving log pos gap
  refine le_trans (Law.pr_mono _ fun y => mt ?_) (good.trans (one_div_level_le pos lt.le))
  rintro ⟨hy, secure, hσ, small⟩
  have le : 30 * (p n + 1) ≤ ℓ n := le_trans (by gcongr) saving
  replace gap : (level β' n + 1) * (7 * 2 ^ Fintype.card (X ⟨⟨n, y⟩, hy⟩) + c ⟨⟨n, y⟩, hy⟩) ≤ level β n :=
    le_trans (Nat.mul_le_mul (pow_one _).ge (loss _ pos)) gap
  have points := Nat.two_pow_pos (Fintype.card (X ⟨⟨n, y⟩, hy⟩))
  have secure' := (χ _).tables_secure (S' := level β' n) secure (by nlinarith)
  have error : (7 * 2 ^ Fintype.card (X ⟨⟨n, y⟩, hy⟩) : ℝ) * (1 / level β n) ≤ 1 / level β' n :=
    mul_one_div_le_one_div (level_pos ..) (by exact_mod_cast le_trans (by nlinarith) gap)
  refine ⟨hy, (χ _).tables_correct (show 12 * p n + 15 ≤ _ by omega), ⟨secure'.coin.mono le_rfl error,
    fun k' P P' same => (secure'.table k' P P' same).mono le_rfl error⟩, by positivity, ?_⟩
  rw [(χ _).add_eq_card]
  refine le_trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ ((χ _).lens_le (hD _))).trans
    (cubic_size_mul_le hσ _))) ?_
  rwa [mul_assoc, ← pow_add, Nat.add_sub_cancel' le]

end Pke.IndependentFactors
