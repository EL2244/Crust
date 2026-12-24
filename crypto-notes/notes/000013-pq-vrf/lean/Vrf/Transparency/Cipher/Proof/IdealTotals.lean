import Vrf.Transparency.Cipher.Statement.IdealTotals
import Vrf.Transparency.Quantum.Main
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Core Fintype
set_option exponentiation.threshold 400
theorem mode_le (r : ℕ) {q d h W : ℝ} (hW : work q d h ≤ W) : modeFigure r (work q d h) ≤ modeFigure r W := by
  have : 0 ≤ work q d h := sq_nonneg _
  unfold modeFigure; gcongr
theorem sized_or {K F : Type} [AddCommGroup K] [AddCommGroup F] [Fintype K] [Fintype F] {inn out : K →+ F}
    (h : Ideal.Sized 128 inn out ∨ Ideal.Sized 136 inn out) :
    ∃ κ, (κ = 128 ∨ κ = 136) ∧ Ideal.Sized κ inn out ∧ (4 / 2 ^ (320 - κ) : ℝ) ≤ 4 / 2 ^ 184 :=
  h.elim (fun z => ⟨128, .inl rfl, z, by norm_num⟩) fun z => ⟨136, .inr rfl, z, by norm_num⟩
theorem totalAlternating : TotalAlternating := by
  intro X K S F Z Pf K' V _ _ _ _ _ _ inn out Γ T keep cut E₀ ε A q d h l D m n W trees z hE hid hc sp hm he hW
  obtain ⟨κ, a, b, c⟩ := sized_or z
  have := idealAlternating X K S F Z Pf K' V inn out κ 12 Γ T keep cut E₀ ε A q d h l D m n a b hE hid hc sp hm
  rw [show h + D * l + 12 + 2 * m + 1 = h + D * l + 2 * m + 13 by omega] at this
  have := mode_le 1 hW
  push_cast at *; linarith
theorem totalBlock : TotalBlock := by
  intro X K S B Z Pf K' V _ _ _ _ _ _ p H Γ T keep cut E₀ ε A q d h l D m n W trees hK hB hH hE hid hc sp he hW
  have := idealBlock X K S B Z Pf K' V p H 12 Γ T keep cut E₀ ε A q d h l D m n (hK.trans hB.symm).le hH hE hid hc sp
  rw [show h + 2 * 12 + 3 * m = h + 3 * m + 24 by omega, hK, hB, Nat.cast_pow, Nat.cast_ofNat] at this
  have : √(work q d (h + 3 * m + 24 : ℕ) / 2 ^ 128) ≤ √(W / 2 ^ 128) := by gcongr
  push_cast at *; linarith
theorem totalHidden : TotalHidden := by
  intro X K S F Sh C Sd Z Pf K' V _ _ _ _ _ _ _ _ _ _ inn out key short Γ T keep dig le cutA cut first hidden E₀ ε A a u l s q d h W trees
    c real z st hk hE hid h1 h2 h3 h4 ho hq hl ha he hW
  obtain ⟨κ, x, y, w⟩ := sized_or z
  have := idealHidden X K S F Sh C Sd Z Pf K' V inn out key short κ 12 Γ T keep dig le cutA cut first hidden E₀ ε A a u l s q d h
    x y st hk hE hid h1 h2 h3 h4 ho hq (by omega)
  rw [show l + 4 * a * 12 + 1 = l + 48 * a + 1 by omega,
    show h + 12 + 2 * (l + 4 * a * 12) + 7 * a * 12 + 1 = h + 2 * l + 180 * a + 13 by omega] at this
  have m₁ := mode_le 1 hW
  have m₄ := mode_le 4 hW
  have e : (a * 12 : ℝ) ≤ 2 ^ 40 := by exact_mod_cast (mul_comm a 12 ▸ ha)
  have f : 2 * (a * 12 : ℝ) ^ 2 / 2 ^ 320 ≤ 2 * (2 ^ 40) ^ 2 / 2 ^ 320 := by gcongr
  refine this.trans ?_
  simp only [Nat.cast_ofNat, show 12 - 1 = 11 from rfl]
  linarith
theorem shallow : Shallow := by
  have s (a b : ℝ) (h : 0 ≤ b) (e : a = b ^ 2) : √a = b := by rw [e, Real.sqrt_sq h]
  refine ⟨fun d h h0 => ?_, fun d hd => ?_, ?_⟩
  · have : (2 : ℝ) ^ 54 ≤ √(2 ^ 68 * max d (2 ^ 40)) := Real.le_sqrt_of_sq_le (by have := le_max_right d (2 ^ 40); linarith)
    have := Real.sqrt_nonneg h
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) (show (2 : ℝ) ^ 55 ≤ _ by linarith) 2)
  · rw [max_eq_right hd, work, s _ (2 ^ 33) (by positivity) (by norm_num)]
    have : √(2 ^ 67 * 2 ^ 40 : ℝ) ≤ 1.42 * 2 ^ 53 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    have := Real.sqrt_nonneg (2 ^ 67 * 2 ^ 40 : ℝ)
    generalize √(2 ^ 67 * 2 ^ 40 : ℝ) = y at *
    exact (pow_le_pow_left₀ (by positivity) (show 2 ^ 33 + 2 * y ≤ (2 : ℝ) ^ 55 by norm_num at *; linarith) 2).trans (by norm_num)
  · rw [work, Real.sqrt_zero, s _ (2 ^ 44) (by positivity) (by norm_num)]; norm_num
end Vrf.Transparency.Post
