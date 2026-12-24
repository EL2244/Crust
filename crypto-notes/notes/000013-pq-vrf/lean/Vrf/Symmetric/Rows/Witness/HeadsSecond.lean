import Vrf.Symmetric.Rows.Main
/-! # The quantum figure and the counts of the reduction, read at inputs of 256 bits -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Qrom Fintype
open Common hiding right
open Nizk (rom)
set_option exponentiation.threshold 800

theorem seventh {a δ W n c : ℝ} (w : W ≤ 2 ^ 120) (hn : n ≤ 2 ^ 65) (hc : c ≤ 2)
    (h : δ ≤ a + 2 * √(W / 2 ^ 128) + c * √(W / 2 ^ 256) + (3 * W + n) / 2 ^ 128 + 1 / 2 ^ 53) : δ ≤ a + 1 / 7 := by
  have r : √(W / 2 ^ 128) ≤ 1 / 16 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have s : √(W / 2 ^ 256) ≤ 1 / 2 ^ 68 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have := mul_le_mul hc s (Real.sqrt_nonneg _) zero_le_two
  linarith
/-- **The AES-sum VRF** at both sets: beside AES and a second key, δ is at most 2^-12 at the work 2^100 and 1/7 at 2^120. -/
theorem sum_read : let In := Bits (Fin 256); ∀ x ∈ [(17, 121, 18), (9, 115, 17)], ∀ Γ, Γ = Crt.even x.1 x.2.1 → ∀ z r κ i e,
    Grinds z x.2.1 15 → let R := Aes.aesSum In; let C := Aes.aesSumCircuit (In := In) Γ.K; let co := Coins.keyed r κ; let sa := Salting.direct i
    let L := R.form Γ C 15 x.2.2 z co sa; let D := R.told Γ C 15 x.2.2 z co sa (running (S := L.S) L.R L.X e) e rfl (0 : Blk)
    ∀ (μ : PMF Cipher.Dg) (A : (D.outputs _).Player Prop) q l h n, (∀ k, Counted Sum.isLeft Sum.isLeft 1 q l h (A k)) → Sends Sum.isLeft A n →
    n ≤ 2 ^ 64 → let W := work q l (h + 3 * n + 1); let S := sumSetting In
    let a := |prp S.world S.aes (S.prober.run (fun pk => apart Pt.law (D.reduce μ A pk)) ())| + S.second
    let δ := (D.simulator _ (unif _) (unif _)).delta (Normal.world (rom (.random (sumLaw In)) Pt.law) _ μ) (fun _ => μ) A
    (W ≤ 2 ^ 100 → δ ≤ a + 1 / 2 ^ 12) ∧ (W ≤ 2 ^ 120 → δ ≤ a + 1 / 7) := by
  intro In x hx Γ hΓ z r κ i e g R C co sa L D μ A q l h n c s hn W S a δ
  have f w := Top.quantumFigures In x hx Γ hΓ z r κ i e g _ μ A q l h n c s hn w
  exact ⟨fun w => (f (w.trans (by norm_num))).2 w, fun w => seventh (c := 1) (n := 1) w (by norm_num) one_le_two
    (by rw [one_mul]; exact (f (w.trans (by norm_num))).1)⟩
/-- The counts of the attacker on AES. -/
theorem counts_read : ∀ (In : Type) Γ c z co sa H dg n₀, let D := (Aes.aesSum In).told Γ (Aes.aesSumCircuit (In := In) Γ.K) 15 c z co sa H dg n₀ (0 : Blk)
      ∀ (Y : Type) (μ : PMF Y) (A : (D.outputs Y).Player Prop) q l h n, Played Sum.isLeft Sum.isLeft 1 q l h A → Sends Sum.isLeft A n →
      let S := sumSetting In; let B : S.keyed.tested.Player Prop := fun pk => apart Pt.law (D.reduce μ A pk)
      Played S.keyed.tested.mark (· matches .inr (.peek _)) 1 q l h B ∧ Played Sum.isLeft Sum.isLeft 1 q l (h + 3 * n + 2) (S.prober.run B) :=
  Top.quantumLifts
end Vrf.Symmetric.Rows
