import Vrf.Symmetric.AnyKey.Witness.Instances
import Vrf.Symmetric.AnyKey.Proof.Users
import Vrf.Symmetric.Secret.Witness.Applied
/-! # The theorems on bytes, with numbers -/
noncomputable section
namespace Vrf.Symmetric.AnyKey.Witness
open Classical Vrf.Core Vole AsconVrf Fintype Coded
open Common hiding beside right
open Cipher (Dg)

/-- 2^64 classical calls, or 2^32 quantum queries in sequence. -/
def Usual (e : Effort) : Prop := e = .classical (2 ^ 64) ∨ e = .quantum (2 ^ 32) (2 ^ 32) 0
theorem work_usual {e : Effort} (he : Usual e) {n : ℕ} (hn : n ≤ 2 ^ 28) : e.work n ≤ 5 * 2 ^ 64 := (work_mono e hn).trans <| by
  rcases he with rfl | rfl
  · norm_num [Effort.work]
  · have a : √((0 + 2 ^ 28 : ℕ) : ℝ) = 2 ^ 14 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    have b : √(((2 ^ 32 : ℕ) : ℝ) * (2 ^ 32 : ℕ)) = 2 ^ 32 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    rw [Effort.work, Core.work, a, b]; norm_num
theorem err_usual (s : Size) {e : Effort} (he : Usual e) : crateErr (P s Bytes) e 2 ≤ 1 / 2 ^ 61 := by
  have w := work_usual he (n := (2 + 1) * (640 + Cipher.nv (P s Bytes)) + 653) (by have := nv_le s; omega)
  refine (figures _ e 2 (w.trans ?_)).trans ?_
  · rcases he with rfl | rfl <;> norm_num
  · calc _ ≤ 1.01 * (5 * 2 ^ 64) / 2 ^ 128 := by gcongr
      _ ≤ (1 / 2 ^ 61 : ℝ) := by norm_num
/-- With such an effort, two claims hold a wrong output with chance at most 2^-61, a set of mass 2^-128 is hit with chance at most 2^-61,
and inputs of mass 2^-128 are steered by at most 2^-30. An honest proof is never wrong. -/
def OneSet : Prop := ∀ s e, Usual e → let S := scheme s (id : Bytes → Bytes); let μ := (unif Dg).map str
  (∀ A, e.Fits Qrom.all (A ()) → Short 2 A →
    S.wrong (world s) ((writing s id).truth ((aesFrame _ (P s Bytes)).truth.hashed _)) A ≤ 1 / 2 ^ 61) ∧
  (∀ target A, e.Fits Qrom.all (A ()) → (∀ k x, mass μ (target k x) ≤ 1 / 2 ^ 128) → S.hits (world s) target A ≤ 1 / 2 ^ 61) ∧
  (∀ N χ want (A : S.Owner 2 N), e.Fits Sum.isLeft (A ()) → (∀ x, mass χ {xs | ∃ i, xs i = x} ≤ 1 / 2 ^ 128) →
    S.steers (world s) χ want A ≤ S.allowed (world s) χ want A μ + 1 / 2 ^ 30) ∧
  ∀ U A, (S.system U).chance (world s) (Scheme.errs U) A = 0
attribute [local irreducible] crateErr in
theorem oneSet : OneSet := fun s e he => by
  intro S μ
  obtain ⟨-, -, a, c⟩ := onBytes s Bytes id Function.injective_id
  refine ⟨fun A f h => (a.wrong e 2 A f h).trans (err_usual s he), fun t A f h => (a.hits e t A _ f (by positivity) h).trans ?_,
    fun N χ want A f h => (a.steers e 2 N χ want A _ f (by positivity) h).trans ?_, c.errs⟩
  · calc _ ≤ 5 * 2 ^ 64 * (1 / 2 ^ 128 : ℝ) := by gcongr; exact work_usual he (by norm_num)
      _ ≤ _ := by norm_num
  · have w := work_usual he (n := 0) (by norm_num)
    have : √(e.work 0 * (1 / 2 ^ 128)) ≤ 5 / 2 ^ 33 := Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
    have := err_usual s he
    rw [add_assoc]; exact add_le_add_right (by linarith) _
/-- Across the three sets, a wrong output or a fork has chance at most 2^-59, for the true output of each set. -/
def ThreeSets : Prop := ∀ e, Usual e → let S := anySet (id : Bytes → Bytes)
  (∃ T : S.Truth, (∀ s pk x, T.at' pk x = (((writing s id).truth ((aesFrame _ (P s Bytes)).truth.hashed _)).at' pk x).via (trim s)) ∧
    ∀ A, e.Fits Qrom.all (A ()) → Short 2 A → S.wrong wideWorld T A ≤ 1 / 2 ^ 59) ∧
  ∀ A, e.Fits Qrom.all (A ()) → S.forks wideWorld A ≤ 1 / 2 ^ 59
attribute [local irreducible] crateErr in
theorem threeSets : ThreeSets := fun e he => by
  obtain ⟨T, a, b, c⟩ := allSets Bytes id Function.injective_id
  have : crateErr (P .recommended Bytes) e 2 + crateErr (P .fast Bytes) e 2 + crateErr (P .slow Bytes) e 2 ≤ 1 / 2 ^ 59 := by
    linarith [err_usual .recommended he, err_usual .fast he, err_usual .slow he]
  exact ⟨⟨T, a, fun A f h => (b e 2 A f h).trans this⟩, fun A f => (c e A f).trans this⟩
/-- After 2^64 calls and 2^64 requests the error beside the listing game is 2^-42. -/
def SecretAt : Prop := ∀ (s : Size) (In : Type) [Finite In] (bytes : In → Bytes), bytes.Injective →
  let U := (AsconVrf.crate In (setting s)).lasting 1 false true; let S := (scheme s bytes).system U
  ∀ A : S.Tester, (∀ k, Law.Calls Sum.isLeft (A k) (2 ^ 64)) → (∀ k, Law.Calls onRequest (A k) (2 ^ 64)) →
    S.pseudorandom (world s) (fun _ => (unif Dg).map str) A ≤ 1 / 2 ^ 42 + (aesFrame In _).keyed.listing (aesWorld In (setting s))
      (crateLister In (setting s) 4 (((writing s bytes).tester (back s bytes) U (Hashes.law s)).run A))
attribute [local irreducible] Cipher.hideErr₂ in
theorem secretAt : SecretAt := fun s In _ bytes hb A a b => (secretOnBytes s In bytes 4 hb (by omega) A _ _ a b).trans
  (add_le_add_left (hide_small In (setting s) (setting_crate s) (setting_wired s) le_rfl le_rfl) _)
end Vrf.Symmetric.AnyKey.Witness
