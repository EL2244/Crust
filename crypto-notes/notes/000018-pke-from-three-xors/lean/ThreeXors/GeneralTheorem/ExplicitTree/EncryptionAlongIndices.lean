import ThreeXors.Background.Translation.CircuitsSchemesAndMachines
import ThreeXors.GeneralTheorem.ExplicitTree.TreeAndStatements
import ThreeXors.GeneralTheorem.Parameters.ObfuscationFromTwoScales

/-! # One scheme along a sequence of indices

In Proposition 29.12 the setting is fixed and the scale follows the security parameter. Here the whole index may follow
it, as `GrowingSettings` needs. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Pke.Keys Pke.IndependentFactors Unif Pke.WeakPrfs.Lin Pke.Schemes

/-- Pad keys, coins and ciphertexts to one length that is polynomial in t (Lemma 29.2(a)). -/
theorem alongSt : OneSchemeAlongIndices := by
  intro ι e m H φ ⟨ω, k, r, c, E, time, good⟩ hφ
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- Follow the indices, and pad to a polynomial length P.
  replace time := time.pull φ hφ
  obtain ⟨P, long⟩ := (((time.secret.addNat time.key_len).addNat time.coins).addNat time.text).exists_lenExpr_ge
  obtain ⟨E', time', pad⟩ := time.exists_pad (ptime_lenExpr P) long
  obtain ⟨E'', ⟨key, enc, dec⟩, cca⟩ := time'.exists_stringEncryption
  obtain ⟨c, short⟩ := ((PBound.const 4).mul (ptime_lenExpr P).pbound).add (.const 4)
  refine ⟨ThreeXors.Bridge.scheme E'', 3 * c + 1, 2,
    ThreeXors.Bridge.polyTime key, ThreeXors.Bridge.polyTime enc, ThreeXors.Bridge.polyTime dec,
    fun t two β hβ hyp => ?_⟩
  -- Padding enlarges an attacker by a factor 2^O(log t),
  have one : 1 ≤ t.log2 := (Nat.le_log2 (by omega)).2 two
  have up : t < 2 ^ (t.log2 + 1) := Nat.lt_log2_self
  have up' := pow (show t.log2 + 1 + 1 ≤ 3 * t.log2 by omega)
  rw [pow_succ] at up'
  have short : 4 * P.eval t + 4 ≤ 2 ^ (3 * t.log2 * c) :=
    (short t).trans (pow_le_pow_mul (by rw [size_enc_nat]; omega) c)
  have eq : (3 * c + 1) * t.log2 = 3 * t.log2 * c + t.log2 := by ring
  have pos := Nat.two_pow_pos β
  have room : (2 ^ β + 1) * (4 * P.eval t + 4) ≤ 2 ^ (β + (3 * c + 1) * t.log2) :=
    (Nat.mul_le_mul (show _ ≤ 2 ^ (β + 1) by rw [pow_succ]; omega) short).trans ((pow_add ..).ge.trans (pow (by omega)))
  -- and each of the two terms of the advantage is at most half of 2^-β.
  have worse : lv (β + (3 * c + 1) * t.log2) + lv (2 ^ m (φ t) + 1) ≤ lv β := by
    have a := loss_lv (Z := 2) (x := 1) (β := β) (L := β + (3 * c + 1) * t.log2) le_rfl (by omega)
    have b := loss_lv (Z := 2) (x := 1) (β := β) (L := 2 ^ m (φ t) + 1) le_rfl (by omega)
    rw [Nat.cast_two] at a b
    linarith
  exact ThreeXors.Bridge.cca E'' t _ (cca t _ (((pad t).1 _ (good (φ t)).1).trans (lv_le hβ)) fun σ _ A₁ A₂ h₁ h₂ =>
    ((pad t).2 _ _ _ ((good (φ t)).2 _ hyp) room σ A₁ A₂ h₁ h₂).trans worse)

end Pke.GeneralProof
