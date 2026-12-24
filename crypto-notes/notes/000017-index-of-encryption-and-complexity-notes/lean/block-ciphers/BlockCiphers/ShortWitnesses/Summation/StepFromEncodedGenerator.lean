import BlockCiphers.ShortWitnesses.KeysWithoutSampler.SumsFromSolverWithHeaders
import BlockCiphers.ShortWitnesses.Summation.CiphertextsUnderPolynomialValues

/-! The step of the reduction is obtained from a generator that has randomized encodings of degree three
(`stepStatement`). The proof combines the two-outcome ciphertexts (`lock`) with the summation schemes (`Release`)
and checks the bounds on the parameters. -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

theorem stepStatement : StepStatement := by
  obtain ⟨c₁, label⟩ := labelStatement
  obtain ⟨c₃, release⟩ := exists_release
  obtain ⟨c₀, steps⟩ := exists_steps c₁ c₁ c₃
  refine ⟨c₀ + c₁ + c₃ + 2, fun {lam s M t E h ρ y ε G} sec gen h1 hm hΔ hρ ht hy => ?_⟩
  have hΔ2 : 2 * delta lam E h ρ ≤ ρ := le_trans (by gcongr; omega) hΔ
  obtain ⟨hlam, hg, hh⟩ := le_delta (E := E) (h := h) (ρ := ρ) gen.large (by omega)
  have hΔy : 2 ^ delta lam E h ρ ≤ y := (Nat.pow_le_pow_right two_pos (by omega)).trans hy
  have hhΔ : h ≤ 2 ^ delta lam E h ρ := hh.trans Nat.lt_two_pow_self.le
  replace hlam : lam ≤ y := (Nat.le_mul_of_pos_right _ gen.one_le).trans (hlam.trans hΔy)
  replace hg : (lam * 2 ^ h) ^ (c₁ * h) ≤ (2 ^ delta lam E h ρ) ^ c₁ := by rw [pow_mul']; gcongr
  refine steps _ (by omega) sec (fun K σ ρ _ _ A φ S => label sec h1 K σ ρ A φ _ S rfl)
    (release sec gen hm hΔ2 hρ ht hy) hlam (ht.trans hy) (hhΔ.trans hΔy) (sec.two_le.trans hlam)
    (hg.trans (by gcongr)) ?_
  calc _ ≤ 2 ^ delta lam E h ρ * (2 ^ (c₃ * delta lam E h ρ) * (2 ^ delta lam E h ρ) ^ c₁) := by gcongr
    _ = 2 ^ ((c₁ + c₃ + 1) * delta lam E h ρ) := by ring
    _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (by omega))

end Pke.Kdm
