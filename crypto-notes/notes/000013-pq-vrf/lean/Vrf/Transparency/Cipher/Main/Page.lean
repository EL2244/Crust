import Vrf.Transparency.Cipher.Statement.Page
import Vrf.Transparency.Cipher.Main.Forms
/-! The headline claims at the page's numbers. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Fintype Vrf.Nizk Vrf.Vole Vrf.Core Vrf.Qrom Vrf.Math Transparency.Lists Nets
section
variable {F : Whole} {Key Pub U Y S I : Type} [Fintype I] {C : Keys F.G.K Key Pub U Y} {rel : S → Key × Key → Prop} {J : I → Job C rel}
  (e : C.Exact (F.dm + 1)) {r q d h n : ℕ} {W : ℝ} (φ : Form F J) (hr : r ≤ 1812) (hW : work q d (h + 2 ^ 65) ≤ W)
theorem Form.keep_eq : (φ.suite e r).keep = φ.stores := by cases φ <;> rfl
include hW in
theorem page_work {x : ℝ} (hx : x ≤ 2 ^ 65) : 0 ≤ work q d (h + x) ∧ work q d (h + x) ≤ W :=
  ⟨sq_nonneg _, le_trans (by unfold Core.work; gcongr) hW⟩
include hr hW
theorem Form.sound_le : (φ.suite e r).sound q d h ≤ card I * shapeSound φ.chained r W := by
  have r' : (r : ℝ) ≤ 1812 := by exact_mod_cast hr
  cases φ <;> simp only [Form.suite, Form.chained, shapeSound, if_true, Bool.false_eq_true, if_false] <;>
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  · obtain ⟨a, b⟩ := page_work hW (x := 2 * ((90752 + 2 * r : ℕ) : ℝ)) (by push_cast; linarith)
    have := a.trans b
    unfold Select.chainBound; gcongr
  · obtain ⟨a, b⟩ := page_work hW (x := 2 * ((90752 + 2 * r : ℕ) : ℝ)) (by push_cast; linarith)
    gcongr
  · obtain ⟨a, b⟩ := page_work hW (x := 2 * ((256 * (90752 + 2 * r) : ℕ) : ℝ)) (by push_cast; linarith)
    gcongr
  · obtain ⟨a, b⟩ := page_work hW (x := 2 * ((256 * (90752 + 2 * r) : ℕ) : ℝ)) (by push_cast; linarith)
    gcongr
theorem Form.hide_le [Nonempty I] (hn : n ≤ 2 ^ 40) (hs : F.faker.stuck ≤ 1 / 2 ^ 160) : (φ.suite e r).hide q d h n ≤ card I * shapeErr φ.ciphered W := by
  have r' : (r : ℝ) ≤ 1812 := by exact_mod_cast hr
  have n' : (n : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hn
  have s0 : 0 ≤ F.faker.stuck := ENNReal.toReal_nonneg
  obtain ⟨a, b⟩ := page_work hW (x := 0) (by positivity)
  rw [add_zero] at a b
  have W0 : 0 ≤ W := a.trans b
  have x : hideErr F.faker.stuck (work q d h) n ≤ hideErr (1 / 2 ^ 160) W (2 ^ 40) := by unfold hideErr; gcongr
  have y : cipherErr F.faker.stuck (work q d (h + n * ((256 * (90752 + 2 * r) : ℕ) : ℝ))) n ≤ cipherErr (1 / 2 ^ 160) W (2 ^ 40) := by
    obtain ⟨a, b⟩ := page_work hW (x := n * ((256 * (90752 + 2 * r) : ℕ) : ℝ)) (by
      calc _ ≤ (2 ^ 40 * 2 ^ 25 : ℝ) := by gcongr; push_cast; linarith
        _ = _ := by norm_num)
    unfold cipherErr; gcongr
  have I1 : (1 : ℝ) ≤ card I := by exact_mod_cast Fintype.card_pos
  cases φ <;> simp only [Form.suite, Form.ciphered, shapeErr, if_true, Bool.false_eq_true, if_false]
  · refine mul_le_mul_of_nonneg_left (add_le_add x ?_) (Nat.cast_nonneg _)
    unfold Vole.chained; gcongr
  · exact mul_le_mul_of_nonneg_left (x.trans (le_add_of_nonneg_right (by unfold Vole.chained; positivity))) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left (y.trans (le_add_of_nonneg_right (by positivity))) (Nat.cast_nonneg _)
  · have z : (n : ℝ) ^ 2 / 2 ^ 128 ≤ card I * ((2 ^ 40) ^ 2 / 2 ^ 128) := le_trans (by gcongr) (le_mul_of_one_le_left (by positivity) I1)
    exact (add_le_add (mul_le_mul_of_nonneg_left y (Nat.cast_nonneg _)) z).trans_eq (mul_add ..).symm
end
theorem stuck_sets {c b : ℕ} (hc : 2 ^ 20 ≤ c) (hb : 256 ≤ b) :
    (asconSet c b).faker.stuck ≤ 1 / 2 ^ 160 ∧ (aesSet c b).faker.stuck ≤ 1 / 2 ^ 160 :=
  have g := givingUp c 1 0 hc
  ⟨((coveredAt c 1 b hb).2.2 _ _ _ 0).2.trans_le g.1, ((coveredAt c 1 b hb).2.2 _ _ _ 0).2.trans_le (g.2.2.1.trans (by norm_num))⟩
section
variable {G X U Y Key Pub : Type} {R : G → Type} {L : Labelling R U Y Key Pub} {Ψ : Suite L.rel} {q d h : ℕ} {ε : ℝ}
theorem AnswersAt.mono {ε'} (a : AnswersAt L Ψ q d h ε) (e : ε ≤ ε') : AnswersAt L Ψ q d h ε' := fun G Pk D N R E pub T B w c =>
  (a G Pk D N R E pub T B w c).trans (by gcongr)
theorem StaysAt.mono {ε'} (a : StaysAt L Ψ q d h ε) (e : ε ≤ ε') : StaysAt L Ψ q d h ε' := fun G Pk D N R E pub T B w x c =>
  (a G Pk D N R E pub T B w x c).trans (by gcongr)
theorem PrivateAt.mono {E : Env G R} {νX : X → PMF U} {mode keep N n ε'} [NeZero N] (a : PrivateAt L Ψ E νX keep mode N q d h n ε) (e : ε ≤ ε') :
    PrivateAt L Ψ E νX keep mode N q d h n ε' := fun cut A x y z => (a cut A x y z).trans (by gcongr)
theorem Suite.Private.at {E : Env G R} {νX : X → PMF U} {mode keep} (a : Ψ.Private L E νX mode) (k : Ψ.keep = keep)
    (e : Ψ.hide q d h (2 ^ 40) ≤ ε) : PrivateAt L Ψ E νX keep mode 12 q d h (2 ^ 40) (2 * ε) := k ▸ (a 12 q d h _).mono (by gcongr)
end
theorem asconPage : AsconPage := by
  intro X S _ _ long c b q d h W o e φ hc hb hW L Ψ
  obtain ⟨x, y⟩ := asconForms X S long c b 18 3 o e φ hb (by omega)
  have s := (φ.sound_le e (r := 1058) (by norm_num) hW).trans_eq (show _ = 5 * shapeSound φ.chained 1058 W by simp)
  exact ⟨(x q d h).1.mono s, (x q d h).2.mono s,
    y.at (φ.keep_eq e) ((φ.hide_le e (by norm_num) hW le_rfl (stuck_sets hc hb).1).trans_eq (by simp))⟩
theorem aesPage : AesPage := by
  intro X S _ _ P H c b q d h W o e φ hc hb hH hW L Ψ
  obtain ⟨x, y⟩ := aesForms X S P H c b 18 3 o e φ hb (by omega) hH
  have s := (φ.sound_le e (r := 1386) (by norm_num) hW).trans_eq (show _ = 5 * shapeSound φ.chained 1386 W by simp)
  exact ⟨(x q d h).1.mono s, (x q d h).2.mono s,
    y.at (φ.keep_eq e) ((φ.hide_le e (by norm_num) hW le_rfl (stuck_sets hc hb).2).trans_eq (by simp))⟩
theorem historyPage : HistoryPage := by
  intro X S C Sd A G N _ _ _ _ R E long c b n q d h q' d' h' W o o' e H T φ hc hb hE hW hW' Ψ γ V B ap hs cq cq'
  have x := historyForms X S C Sd A G N R E long c b 18 16 3 n (2 ^ 40) q d h q' d' h' _ o o' e H T φ hb (by omega) hE B ap
    (by positivity) hs cq cq'
  have y := (φ.sound_le e (r := 1812) le_rfl hW).trans_eq (show _ = 6 * shapeSound φ.chained 1812 W by simp)
  have z : work q' d' (h' + n + 1) * (1 / 2 ^ 128) ≤ W / 2 ^ 128 := by rw [mul_one_div]; gcongr
  refine x.trans ?_
  rw [add_right_comm _ (W / _), add_right_comm _ (W / _)]
  exact add_le_add (add_le_add_left (add_le_add_left y _) _) z
theorem hiddenPage : HiddenPage := by
  intro X S C Sd _ _ _ _ _ long c b a u l s q d h first W o o' e dig le cutA cut hidden φ hc hb hW ha hn Ψ γ L V A M B h1 h2 h3 h4 h5 h6
  have x := hiddenForms X S C Sd long 12 c b 18 16 3 a u l s q d h first o o' e dig le cutA cut hidden φ hb A h1 h2 h3 h4 h5 h6
  have y := (φ.hide_le e (r := 1812) le_rfl hW hn (stuck_sets hc hb).1).trans_eq (show _ = 6 * shapeErr φ.ciphered W by simp)
  have z : (2 * (a * (12 : ℕ)) ^ 2 / 2 ^ 320 : ℝ) ≤ 2 * (2 ^ 40) ^ 2 / 2 ^ 320 := by
    gcongr; rw [mul_comm]; exact_mod_cast ha
  simp only [B, ← φ.keep_eq e (r := 1812)] 
  refine x.trans ?_
  exact add_le_add (add_le_add_left (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left y zero_le_two) _) _) _) z
end Vrf.Transparency.Post
