import Vrf.Symmetric.Rows.Statement.QuantumFigures
import Vrf.Symmetric.Rows.Proof.QuantumSum
import Vrf.Vole.QuantumHide.Main
import Vrf.Symmetric.Quantum.Witness.Controls
import Vrf.Symmetric.Quantum.Proof.Named
/-! # The quantum bounds at the page's sets -/
noncomputable section
namespace Vrf.Symmetric.Rows.QFig
open Classical Vrf.Core Vole Qrom Fintype AsconVrf
open Common hiding beside right
theorem stuck_ground (F : LeanForm) (C : F.X.Chain F.R) (dg n₀) {b d} (h : Ample b d) (hc : Nat.card F.G.Chal = 2 ^ b) (h₁ : F.z.counters = 2 ^ 32)
    (h₂ : F.z.num = 2 ^ (b - 64) / d) (h₃ : F.z.den = 2 ^ 64) :
    (leanFaker F.G F.z C dg n₀ F.sa F.co).stuck ≤ 1 / 2 ^ 700 := by
  have : (leanFaker F.G F.z C dg n₀ F.sa F.co).stuck = (1 - valid F.G F.z fun _ => True) ^ F.z.counters := hashedStuck ..
  rw [this, h₁, valid, h₂, h₃]; exact invalid_small h hc
theorem root_le {x : ℝ} (k : ℕ) (h : x ≤ (1 / 2 ^ k) ^ 2) : √x ≤ 1 / 2 ^ k := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
theorem tiny {s : ℝ} (h : s ≤ 1 / 2 ^ 700) : s ≤ 1 / 2 ^ 250 :=
  h.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega)))
theorem run_le {W V n s m : ℝ} (W0 : 0 ≤ W) (l : W ≤ V) (hV : V ≤ 2 ^ 124) (hn : n ≤ 2 ^ 64) (s0 : 0 ≤ s) (hs : s ≤ 1 / 2 ^ 700) (hm : 2 ^ 128 ≤ m) :
    √(W * (max (1 / 2 ^ 128) (1 / m) + s)) + 2 * (n * s + (0 + 0)) + √(W * (1 / 2 ^ 256)) ≤ √(V / 2 ^ 128) + √(V / 2 ^ 256) + 1 / 2 ^ 54 := by
  rw [max_eq_left (one_div_le_one_div_of_le (by positivity) hm), mul_add, mul_one_div, mul_one_div]
  replace hs := tiny hs
  have a : √(W / 2 ^ 128 + W * s) ≤ √(W / 2 ^ 128) + √(W * s) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have : 0 ≤ 2 * √(W / 2 ^ 128) * √(W * s) := by positivity
    linarith
  have b := root_le 63 (x := W * s) ((mul_le_mul (l.trans hV) hs s0 (by positivity)).trans (by norm_num))
  have c : n * s ≤ 2 ^ 64 * (1 / 2 ^ 250) := mul_le_mul hn hs s0 (by positivity)
  have d : √(W / 2 ^ 128) ≤ √(V / 2 ^ 128) := by gcongr
  have e : √(W / 2 ^ 256) ≤ √(V / 2 ^ 256) := by gcongr
  generalize √(W / 2 ^ 128 + W * s) = x, √(W / 2 ^ 128) = x₁, √(W / 2 ^ 256) = x₂, √(V / 2 ^ 128) = x₃, √(V / 2 ^ 256) = x₄, √(W * s) = x₅ at *
  norm_num at b c ⊢; linarith
theorem roots {W : ℝ} (h : W ≤ 2 ^ 100) : √(W / 2 ^ 128) ≤ 1 / 2 ^ 14 ∧ √(W / 2 ^ 252) ≤ 1 / 2 ^ 76 ∧ √(W / 2 ^ 256) ≤ 1 / 2 ^ 78 :=
  ⟨root_le _ ((div_le_div_of_nonneg_right h (by positivity)).trans (by norm_num)), root_le _ ((div_le_div_of_nonneg_right h (by positivity)).trans (by norm_num)),
    root_le _ ((div_le_div_of_nonneg_right h (by positivity)).trans (by norm_num))⟩
theorem hides_mono (F : LeanForm) {C dg n₀ one ε} {ε' : ℝ → ℝ → ℝ → ℝ} (h : F.QHides C dg n₀ one ε)
    (l : ∀ W (n : ℕ) W', 0 ≤ W → ε (leanFaker (R := F.R) F.G F.z C dg n₀ F.sa F.co).stuck W n W' ≤ ε' W n W') : F.QHides C dg n₀ one fun _ => ε' :=
  fun G U _ RG E wit owner p j q d k n a b c e => (h G U RG E wit owner p j q d k n a b c e).trans (l _ _ _ (Proof.work_nonneg ..))
theorem basis {Γ τ b} (v : Even Γ τ b) : Nonempty (Blk ≃ₗ[F2] Γ.K) := ⟨.ofFinrankEq _ _ (Nat.pow_right_injective (le_refl 2) (by
    have a := Module.natCard_eq_pow_finrank (K := F2) (V := Blk)
    have c := Module.natCard_eq_pow_finrank (K := F2) (V := Γ.K)
    rw [Nat.card_zmod] at a c
    exact a.symm.trans ((Nat.card_eq_fintype_card.trans card_blk).trans (v.field.symm.trans c))))⟩
theorem chal {Γ τ b} (v : Even Γ τ b) : Nat.card Γ.Chal = 2 ^ b := by
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_congr (Equiv.subtypeUnivEquiv fun p => v.lead _), v.bits]
theorem turns {Γ τ b} (v : Even Γ τ b) : ∑ i, (Γ.n i + 1) ≤ 128 := by
  have := v.bits; rw [Nat.card_eq_fintype_card, card_sigma] at this
  simp only [card_fin] at this; exact this.trans_le (by have := v.range; omega)
/-- LeanSalted at these sizes. -/
theorem fresh_hides (F : LeanForm) {τ b d} (v : Even F.G τ b) (t9 : 9 ≤ τ) (am : Ample b d) (f : F.Fine) (hH : card F.Head = 128)
    (hC : 2 ^ 128 ≤ card F.Com) (cv : F.z.covers) (hs : card F.z.Salt = 2 ^ 256) (hD : card F.z.D = 2 ^ 256) (h₁ : F.z.counters = 2 ^ 32)
    (h₂ : F.z.num = 2 ^ (b - 64) / d) (h₃ : F.z.den = 2 ^ 64) (co : F.co = .fresh) (sa : F.sa = .hashed) (mo : F.R.more = 0) :
    F.QHides (digests (S := F.S) _ _) id rfl true fun _ => freshErr (card F.z.Sent) := by
  refine hides_mono F (leanSalted F 128 f cv (by rwa [hH])).2 fun W n W' w => ?_
  obtain ⟨f₁, f₂⟩ := leanSizes F hH (v.τ ▸ t9) (turns v) hs
  have r : √(W * F.spread 128) ≤ √(W / 2 ^ 252) := by rw [← mul_one_div]; gcongr
  have r' := many_le (n := n) (stuck_ground F (digests (S := F.S) _ _) id rfl am (chal v) h₁ h₂ h₃)
  have c₂ : F.co.load = 0 := by rw [co, Coins.load]; nofun
  have c₃ : meet F.sa F.co n W' = n ^ 2 / 2 / card F.z.Sent + W' ^ 2 / 2 ^ 256 := by
    rw [co, sa]; exact congrArg (_ + W' ^ 2 / ·) (by exact_mod_cast hs)
  have : (2 : ℝ) * (1 / 2 ^ 290) ≤ 1 / 2 ^ 128 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ']; exact pow_le_pow_right₀ one_le_two (by omega)
  beta_reduce
  rw [salted, chained, freshErr, hH, c₂, c₃, hD, mo, mul_zero, Real.sqrt_zero, div_right_comm, add_div, Nat.cast_pow, Nat.cast_ofNat]
  simp only [mul_div_assoc] at r' ⊢
  generalize (1 : ℝ) / 2 ^ 290 = u, (n : ℝ) / 2 ^ 700 = u', (n : ℝ) ^ 2 / 2 ^ 256 = u₂, W' ^ 2 / 2 ^ 256 = u₃ at *
  push_cast; linarith
theorem fresh_small {W n W' : ℝ} (n0 : 0 ≤ n) (hn : n ≤ 2 ^ 64) (hW : W ≤ 2 ^ 100) (hW' : |W'| ≤ 2 ^ 100) : freshErr (2 ^ 256) W n W' ≤ 1 / 2 ^ 14 + 1 / 2 ^ 40 := by
  obtain ⟨a, b, -⟩ := roots hW
  have d := root_le 46 (x := W * n / 2 ^ 256) ((div_le_div_of_nonneg_right (mul_le_mul hW hn n0 (by positivity)) (by positivity)).trans (by norm_num))
  have f : n ^ 2 ≤ (2 ^ 64) ^ 2 := pow_le_pow_left₀ n0 hn 2
  have g : W' ^ 2 ≤ (2 ^ 100) ^ 2 := sq_abs W' ▸ pow_le_pow_left₀ (abs_nonneg _) hW' 2
  have e : 2 * n / 2 ^ 700 ≤ 2 * 2 ^ 64 / 2 ^ 250 := by gcongr <;> norm_num
  rw [freshErr]
  generalize 2 * n / 2 ^ 700 = u, √(W / 2 ^ 128) = x₁, √(W / 2 ^ 252) = x₂, √(W * n / 2 ^ 256) = x₃ at *
  norm_num at a b d e f g ⊢; linarith
theorem freshHides : FreshHides := by
  refine ⟨fun G RG M _ _ x hx Γ hΓ t R C fs ex => ?_,
    fun W n W' a b c d => (fresh_small a b c d).trans (by norm_num), fun W W' => ?_⟩
  · intro L
    obtain ⟨p, am, t9, c⟩ : (x.1, x.2.1) ∈ pairs ∧ Ample x.2.1 x.2.2.2 ∧ 9 ≤ x.1 ∧ 128 ≤ 8 * x.2.2.1 := by clear * - hx; revert x; decide +kernel
    have v := even p hΓ
    clear hΓ
    have fin : Finite (Pt (S := L.S) L.R L.X) := @Quantum.Witness.finite_pt L.S L.R L.X fs _ _ _ (inferInstanceAs (Finite Unit)) (inferInstanceAs (Finite Unit)) _ _ _ _
    exact fresh_hides L v t9 am ⟨v.exact, Circuit.graded _ ex.graded, fin, trivial⟩ (card_fin _)
      (by rw [Real.card_bits]; exact Nat.pow_le_pow_right two_pos c) rfl card_dg card_dg rfl rfl rfl rfl rfl rfl
  · have : (2 : ℝ) * (2 ^ 64) ^ 2 / 2 ^ 128 = 2 := by norm_num
    rw [freshErr, this]
    have : 0 ≤ √(W / 2 ^ 128) + 2 * √(W / 2 ^ 252) + 12 * √(W * 2 ^ 64 / 2 ^ 256) + (4 * W' ^ 2 + 12 * (2 ^ 64) ^ 2) / 2 ^ 256 := by positivity
    have : (0 : ℝ) ≤ 2 * 2 ^ 64 / 2 ^ 700 := by positivity
    have : (0 : ℝ) ≤ 1 / 2 ^ 128 := by positivity
    linarith
theorem power {c τ : ℕ} (h : 128 ≤ 8 * c * τ) : (2 : ℝ) ^ 128 ≤ (2 ^ (8 * c)) ^ τ := by rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two h
theorem close {δ a W n : ℝ} (hn : n ≤ 2 ^ 66) (hW : W ≤ 2 ^ 100)
    (h : δ ≤ a + 2 * √(W / 2 ^ 128) + 2 * √(W / 2 ^ 256) + (3 * W + n) / 2 ^ 128 + 1 / 2 ^ 39) : δ ≤ a + 1 / 2 ^ 12 := by
  obtain ⟨x, -, y⟩ := roots hW
  generalize √(W / 2 ^ 128) = x₁, √(W / 2 ^ 256) = x₂ at *
  norm_num at *; linarith
theorem join₂ {δ a b r x y t : ℝ} (h : δ ≤ r + a + b + x + t + 1 / 2 ^ 54) (u : r ≤ x + y + 1 / 2 ^ 54) : δ ≤ a + b + 2 * x + y + t + 1 / 2 ^ 53 := by
  norm_num at *; linarith
/-- LeanRuns at these sizes. -/
theorem run_figure (F : LeanForm) (e) {τ b d c r κ i} (v : Even F.G τ b) (am : Ample b d) (g : Grinds F.z b d) (hH : card F.Head = 128)
    (hC : card F.Com = 2 ^ (8 * c)) (t : 128 ≤ 8 * c * τ) (co : F.co = .keyed r κ) (sa : F.sa = .direct i) {W V n W' : ℝ} (W0 : 0 ≤ W) (l : W ≤ V)
    (hV : V ≤ 2 ^ 124) (hn : n ≤ 2 ^ 64) : let s := (leanFaker F.G F.z (running (S := F.S) F.R F.X e) e rfl F.sa F.co).stuck
    √(W * (max (1 / 2 ^ card F.Head : ℝ) (1 / card F.Com ^ F.G.τ) + s)) + 2 * (n * s + meet F.sa F.co n W') + √(W * F.co.load) ≤
      √(V / 2 ^ 128) + √(V / 2 ^ 256) + 1 / 2 ^ 54 := by
  intro s
  have c₁ : F.co.load = 1 / 2 ^ 256 := by rw [co, Coins.load, g.2.2.2]; norm_num
  have c₂ : meet F.sa F.co n W' = 0 + 0 := by rw [co, sa]; rfl
  rw [c₁, c₂, hH, hC, Nat.cast_pow, Nat.cast_ofNat]
  exact run_le W0 l hV hn ENNReal.toReal_nonneg (stuck_ground F _ e rfl am (chal v) g.1 g.2.1 g.2.2.1) (power (v.τ ▸ t))
end Vrf.Symmetric.Rows.QFig
