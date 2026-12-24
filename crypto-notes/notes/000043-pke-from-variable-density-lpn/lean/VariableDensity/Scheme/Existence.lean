import Shared.Cryptography.Approximate.Permutations
import Shared.Cryptography.Noise.Sampling
import Shared.LinearAlgebra.GrowthTactic
import VariableDensity.Scheme.Correctness

/-!
# From the scheme to public-key encryption in the textbook sense

In the textbook definition the parties have fair coins and a strict bound on their time, so they cannot draw a secret of
fixed weight exactly. But they can draw keys and ciphertexts to within a statistical distance of `2 ^ (-N)`, and that changes
the error and the advantage only negligibly.
-/

noncomputable section
namespace VariableDensity
open Complexity Cryptography Filter

/-- Sampling errors of `δ` in key generation and encryption add at most `4 δ` to the error and to the advantage. -/
theorem secure_of_close {PK SK M C : Type} [Bits PK] [Bits C] {E : Encryption PK SK M C} {S : ℕ} {ε δ : ℝ}
    (correct : E.Correct ε) (hides : E.Hides S ε) {gen : Law (PK × SK)} {enc : PK → M → Law C} (keys : Close δ gen E.gen)
    (texts : ∀ pk m, Close δ (enc pk m) (E.enc pk m)) :
    Encryption.Correct { E with gen, enc } (ε + 4 * δ) ∧ Encryption.Hides { E with gen, enc } S (ε + 4 * δ) := by
  have received (m) : Close (δ + δ) (Encryption.received { E with gen, enc } m) (E.received m) :=
    keys.bind_bind fun k => (texts k.1 m).map _
  have view (m) : Close (δ + δ) (Encryption.view { E with gen, enc } m) (E.view m) :=
    keys.bind_bind fun k => (texts k.1 _).map _
  refine ⟨Encryption.correct_iff.2 fun m => ?_, fun m m' => ?_⟩
  · linarith [(received m).pr_le (· ≠ some m), Encryption.correct_iff.1 correct m, keys.nonneg]
  · exact (((view _).indist.trans (hides m m')).trans (view _).symm.indist).mono le_rfl (by linarith)

/-! ## The algorithms on a Turing machine -/

section
variable {α : Type} {e : α → Tree} {N : α → ℕ}

@[ptime] theorem ptime_h₀ (hN : PTime e N) : PTime e fun a => h₀ (N a) :=
  .of_pdec_le (by simp only [h₀_le_iff]; ptime) (hN.pbound.of_le fun a => h₀_le (N a))

@[ptime] theorem approx_noise (hN : PTime e N) : PApprox e fun a => bernoulliBit (η₀ (N a)) :=
  PSample.approx (by simp only [η₀_eq]; ptime)

end

/-- Keys can be drawn to any precision in polynomial time. -/
theorem approx_gen : PApprox enc fun N => (scheme N).gen := by
  simp only [scheme, genOnce, Law.bind_eq, Law.pure_eq, bernoulliBits]
  ptime

/-- So can ciphertexts. -/
theorem approx_enc : PApprox (ext enc fun N => PublicKey N × F2) fun p => (scheme p.1).enc p.2.1 p.2.2 := by
  simp only [scheme, encOnce, Law.bind_eq, Law.pure_eq, bernoulliBits]
  ptime

theorem efficient_dec : Efficient fun N => Function.uncurry (scheme N).dec := by
  simp only [scheme, decrypt]
  efficient

/-! ## Existence -/

/-- The size `2 ^ (c log N)` is `N ^ c`, and the error `2 ^ (-N / 4)` is negligible. -/
theorem scheme_polynomially (secure : ∀ c : ℝ, ∀ᶠ N : ℕ in atTop, SchemeIsSecure N (c * lg N)) :
    Polynomially fun N S ε => (scheme N).Correct ε ∧ (scheme N).Hides S ε := fun c => by
  have small : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ (-(N : ℝ) / 4) ≤ 1 / (N : ℝ) ^ c := by growth
  filter_upwards [secure c, small, eventually_gt_atTop 0] with N secure small pos
  rw [SchemeIsSecure, size, Real.rpow_neg zero_le_two, Real.two_rpow_mul_logb (Nat.cast_pos.2 pos), Real.rpow_natCast,
    ← Nat.cast_pow, Nat.floor_natCast, inv_eq_one_div] at secure
  exact ⟨(scheme_is_correct N).mono (by rwa [Nat.cast_pow]), secure⟩

/-- **If the scheme resists every polynomial size, then public-key encryption exists.** -/
theorem encryptionExists_of_secure (secure : ∀ c : ℝ, ∀ᶠ N : ℕ in atTop, SchemeIsSecure N (c * lg N)) :
    EncryptionExists Polynomially := by
  obtain ⟨gen, gen_efficient, keys⟩ := approx_gen.exists_sample (k := fun N => N) (by ptime)
  obtain ⟨enc, enc_efficient, texts⟩ := approx_enc.exists_sample (k := fun p => p.1) (by ptime)
  refine .of_scheme (E := fun N => { scheme N with gen := gen N, enc := fun pk m => enc ⟨N, pk, m⟩ })
    ⟨samplable_iff.2 gen_efficient, ppt_iff.2 enc_efficient, efficient_dec⟩
    (Level.reduce (scheme_polynomially secure) (by monotonic) (by monotonic) 2 ?_)
  filter_upwards [eventually_ge_atTop 5] with N large S above below ⟨correct, hides⟩
  have five : (5 : ℝ) ≤ S := by exact_mod_cast large.trans above
  have precise : (1 : ℝ) / 2 ^ N ≤ 1 / (S : ℝ) ^ 2 := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast below)
  have loss : 1 / (S : ℝ) ^ 2 + 4 * (1 / 2 ^ N) ≤ 1 / S :=
    calc _ ≤ 5 * (1 / (S : ℝ) ^ 2) := by linarith
      _ ≤ S * (1 / (S : ℝ) ^ 2) := by gcongr
      _ = _ := by field_simp
  have near := secure_of_close correct hides (keys N) fun pk m => texts ⟨N, pk, m⟩
  exact ⟨near.1.mono loss, near.2.mono (Nat.le_self_pow two_ne_zero S) loss⟩

end VariableDensity
