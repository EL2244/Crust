import BlockCiphers.SecretSBoxes.Constructions.AllLengths
import BlockCiphers.SecretSBoxes.Constructions.Assumptions

/-! If a small circuit computes a key from the codebook, then hardness of key recovery is as good as hardness of
codebook recovery. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Pke.LookupMatrices Pke.WeakPrfs.Lin Filter Goldreich
open LargeSBoxes (SchemeAtAllLengths UnpredictableSums pw)

theorem en_lift {P P' : ℕ → ℕ → ℕ → Prop} {ρ : ℕ} (c : ℕ) (i : ∀ u M j, 0 < u → P u M (2 ^ (j + c * u)) → P' u M (2 ^ j))
    (h : GivesEncryption (AtAllLengths P' ρ)) : GivesEncryption (AtAllLengths P ρ) := by
  refine ⟨fun T => h.1 fun q => ?_, fun s hs ⟨N, T⟩ => h.2 (2 * s) (by omega) ?_⟩
  · obtain ⟨N, T⟩ := T (q + c)
    exact ⟨N + 1, fun u hu j hj => i u _ j (by omega) (T u (by omega) _ (show _ ≤ _ by rw [Nat.add_mul]; exact Nat.add_le_add_right hj _))⟩
  · obtain ⟨N₁, g⟩ := AnyPredicate.en_sub c s hs
    exact ⟨N + N₁ + 1, fun u hu j hj => i u _ j (by omega) (T u (by omega) _ (g u (by omega) j hj))⟩

theorem key_size (c x K u j : ℕ) (u0 : 0 < u) :
    j + c * (K * K * u) + x * (K * u) + 1 ≤ j + (c * (K * K) + x * K + 1) * u := by
  have : (c * (K * K) + x * K + 1) * u = c * (K * K * u) + x * (K * u) + u := by ring
  omega

theorem aesLikeKey_allLengths (ak : AesLikeKeyStep) {K ρ : ℕ} (hK : 2 ≤ K)
    (a : GivesEncryption (AtAllLengths (fun u => CodebookHardAt (IsAesLike K u)) ρ)) :
    GivesEncryption (KeyRecoveryIsHard (AesLikeDesign K) ρ) := by
  obtain ⟨c, ak⟩ := ak
  exact GivesEncryption.of_imp (keyAssumptionStep _ ρ) (en_lift _ (fun u M j u0 => in_ded (fun _ ⟨L, h, x⟩ => x ▸ ⟨ak K u L hK u0 h,
    fun S k => ⟨S, L, fun r c i _ _ y => k r c i y, h, rfl⟩⟩) (key_size c K K u j u0)) a)

theorem feistelKey_allLengths (ek : FeistelKeyStep) {K ρ : ℕ} (hK : 2 ≤ K)
    (e : GivesEncryption (AtAllLengths (fun u => CodebookHardAt (IsFeistel K u)) ρ)) :
    GivesEncryption (KeyRecoveryIsHard (FeistelDesign K) ρ) := by
  obtain ⟨c, ek⟩ := ek
  exact GivesEncryption.of_imp (keyAssumptionStep _ ρ) (en_lift _ (fun u M j u0 => in_ded (fun _ ⟨L, h, x⟩ => x ▸ ⟨ek K u L hK u0 h,
    fun S k => ⟨_, _, L, fun r => ⟨fun i _ _ y => k r 0 i y, fun i _ _ y => k r 1 i y, h r⟩, rfl⟩⟩) (key_size c 2 K u j u0)) e)

end BlockCiphers.SecretSBoxes
