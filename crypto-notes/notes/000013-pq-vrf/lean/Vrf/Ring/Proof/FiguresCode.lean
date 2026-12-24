import Vrf.Ring.Statement.Figures
import Vrf.Ring.Proof.PresetsCode
import Vrf.Ring.Proof.CalledComplete
import Vrf.Ring.Proof.SharedAscon
/-! # The figures for the 4,428 B proof -/
noncomputable section
namespace Vrf.Ring
open Common Classical Vrf.Ideal Vrf.Vole
set_option exponentiation.threshold 400
theorem sq_le {N F : ℝ} (a : 0 ≤ N) (b : N ≤ F) : N ^ 2 / 2 ^ 256 ≤ F ^ 2 / 2 ^ 256 :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ a b 2) (by positivity)
theorem figure_eq (c c' h n : ℕ) :
    figure c c' h n = c * ((h + 2 ^ 19 * n) / 2 ^ 128) + c' * ((h + 2 ^ 19 * n) ^ 2 / 2 ^ 256) := by rw [figure]; ring
theorem figuresSmall : FiguresSmall := fun c hc c' hc' h n => by
  have k {F G : ℝ} (a : (h + 2 ^ 19 * n : ℝ) ≤ F) (b : 8 * (F / 2 ^ 128) + 16 * (F ^ 2 / 2 ^ 256) ≤ G) : figure c c' h n ≤ G := by
    rw [figure_eq]
    refine le_trans (add_le_add (mul_le_mul (by exact_mod_cast hc) ?_ (by positivity) (by positivity))
      (mul_le_mul (by exact_mod_cast hc') (sq_le (by positivity) a) (by positivity) (by positivity))) b
    exact div_le_div_of_nonneg_right a (by positivity)
  refine ⟨fun a b => k (F := 2 ^ 101 + 2 ^ 19 * (2 ^ 94 + 1)) ?_ (by norm_num), fun a b => k (F := 2 ^ 81 + 2 ^ 19 * (2 ^ 64 + 1)) ?_ (by norm_num)⟩
  all_goals exact_mod_cast Nat.add_le_add a (Nat.mul_le_mul_left _ b)
/-- The terms of Lemma 2, where N calls are at most h + 2^19 n. -/
theorem ext_le {N : ℝ} {h n : ℕ} (a : 0 ≤ N) (b : N ≤ h + 2 ^ 19 * n) :
    extErr N ≤ figure 3 7 h n ∧ extErr N + N ^ 2 / 2 ^ 256 ≤ figure 3 8 h n := by
  have := sq_le a b
  have := div_le_div_of_nonneg_right b (show (0 : ℝ) ≤ 2 ^ 128 by positivity)
  simp only [figure_eq, extErr, mul_div_assoc, Nat.cast_ofNat]; constructor <;> linarith
/-- The terms of Lemma 1. -/
theorem zk_le {x N s : ℝ} {h n m : ℕ} (a : 0 ≤ N) (b : N ≤ h + 2 ^ 19 * m) (c : x + 2 * n ≤ h + 2 ^ 19 * m) (d : s ≤ 1 / 2 ^ 1000) :
    zkErr x n N + n * s ≤ figure 5 4 h m ∧ zkErr x n N + 2 * N ^ 2 / 2 ^ 256 + n * s ≤ figure 5 6 h m := by
  have := sq_le a b
  have := div_le_div_of_nonneg_right c (show (0 : ℝ) ≤ 2 ^ 128 by positivity)
  have e : n * s ≤ n / 2 ^ 128 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (d.trans (one_div_pow_le_one_div_pow_of_le one_le_two (by omega))) n.cast_nonneg
  have : (0 : ℝ) ≤ n / 2 ^ 128 := by positivity
  simp only [figure_eq, zkErr, mul_div_assoc, add_div, Nat.cast_ofNat] at *; constructor <;> linarith
theorem figure_add (a a' b b' h n : ℕ) : figure (a + b) (a' + b') h n = figure a a' h n + figure b b' h n := by
  simp only [figure_eq]; push_cast; ring
namespace Code
variable (X M : Type) [Fintype X] (W₀ : Ideal.World)
theorem modelFigures : ModelFigures X M W₀ := by
  obtain ⟨nv, st⟩ := codeStall.1 X M
  refine ⟨fun Y B _ _ β A o a h q s n c f => ?_, fun U o a h v n hn => ?_⟩
  · have k := asconAnyKey setup X M Y B W₀ small β A o a h q s n c f
    have e := (ext_le (N := h + n * 90752) (h := h) (n := n) (by positivity) (by linarith [n.cast_nonneg (α := ℝ)])).1
    simp only [nv, Nat.cast_ofNat] at k
    exact ⟨k.1.trans (add_le_add e le_rfl), fun L => ⟨(k.2 L).1.trans (add_le_add e le_rfl),
      fun Φ => ((k.2 L).2 Φ).trans (add_le_add (add_le_add le_rfl e) le_rfl)⟩⟩
  have k := asconHonest setup X M W₀ small U o a h v n hn
  have z := n.cast_nonneg (α := ℝ)
  simp only [nv, Nat.cast_ofNat] at k
  refine ⟨fun A f => ?_, fun Y _ _ A q c f => ?_⟩
  · linarith [k.1 A f, (zk_le (x := h) (N := h + 2 * n * 90752) (h := h) (n := n) (m := n) (by positivity) (by linarith) (by linarith) st).1]
  · linarith [k.2 Y A q c f, figure_add 5 4 3 7 h (n + 1), (zk_le (x := h + 90752) (N := h + (2 * n + 1) * 90752) (h := h) (n := n) (m := n + 1)
      (by positivity) (by push_cast; linarith) (by push_cast; linarith) st).1,
      (ext_le (N := h + (n + 1) * 90752) (h := h) (n := n + 1) (by positivity) (by push_cast; linarith)).1]
theorem calledFigures : CalledFigures X M W₀ := fun u => by
  obtain ⟨nv, st⟩ := codeStall.1 X M
  refine ⟨fun G RG E B q c => (calledComplete setup lanes X M W₀ u small.exact small.basis G RG E B q c).trans (codeStall.2 _),
    fun Y B _ _ β A o a h q s n c f => ?_, fun U o a h v n hn => ?_⟩
  · have k := calledAnyKey setup lanes X M Y B W₀ u small β A o a h q s n c f
    have e := (ext_le (N := 2 * h + n * 90752) (h := 2 * h) (n := n) (by positivity) (by push_cast; linarith [n.cast_nonneg (α := ℝ)])).2
    simp only [nv, Nat.cast_ofNat] at k
    exact ⟨k.1.trans (add_le_add e le_rfl), fun L => ⟨(k.2 L).1.trans (add_le_add e le_rfl),
      fun Φ g => ((k.2 L).2 Φ g).trans (add_le_add (add_le_add le_rfl e) le_rfl)⟩⟩
  have k := calledHonest setup lanes X M W₀ u small U o a h v n hn
  have z := n.cast_nonneg (α := ℝ)
  simp only [nv, Nat.cast_ofNat] at k
  refine ⟨fun A f => ?_, fun Y _ _ A q c f => ?_⟩
  · exact (k.1 A f).trans (by linarith [(zk_le (x := 2 * h + (90752 + 16) * n) (N := 2 * h + (90752 + 16) * n + 2 * n * 90752)
      (h := 2 * h) (n := n) (m := n) (by positivity) (by push_cast; linarith) (by push_cast; linarith) st).2])
  · exact (k.2 Y A q c f).trans (by linarith [figure_add 5 6 3 8 (2 * h) (n + 1), (zk_le (x := 2 * h + (90752 + 16) * n + 90752 + 16)
      (N := 2 * h + (90752 + 16) * n + 90752 + 16 + 2 * n * 90752) (h := 2 * h) (n := n) (m := n + 1)
      (by positivity) (by push_cast; linarith) (by push_cast; linarith) st).2,
      (ext_le (N := 2 * h + (90752 + 16) * n + (n + 1) * 90752) (h := 2 * h) (n := n + 1) (by positivity) (by push_cast; linarith)).2])
theorem sharedFigures : SharedFigures X M W₀ := fun Y _ _ L o a h q n c hL => by
  obtain ⟨nv, st⟩ := codeStall.1 X M
  have k := codedShared setup lanes X M Y W₀ L o a h q n small c hL
  have z := n.cast_nonneg (α := ℝ)
  simp only [nv, Nat.cast_ofNat] at k
  have e₁ := (ext_le (N := h + n * 90752) (h := h) (n := n) (by positivity) (by linarith)).2
  have e₂ := (zk_le (x := h) (N := h + 2 * n * 90752) (h := h) (n := n) (m := n) (by positivity) (by linarith) (by linarith) st).2
  have e₃ := (zk_le (x := h + 90752 + 16) (N := h + 90752 + 16 + 2 * n * 90752) (h := h) (n := n) (m := n + 1)
    (by positivity) (by push_cast; linarith) (by push_cast; linarith) st).2
  have e₄ := (ext_le (N := h + (n + 1) * 90752) (h := h) (n := n + 1) (by positivity) (by push_cast; linarith)).2
  have e₅ := figure_add 5 6 3 8 h (n + 1)
  refine ⟨fun A f => ⟨fun pl => ((k.1 A f).1 pl).trans (by linarith), (k.1 A f).2.trans (by linarith)⟩,
    fun U => ⟨fun A f l => ((k.2 U).1 A f l).trans (codeStall.2 _), fun hn => ?_⟩⟩
  obtain ⟨k₁, k₂, k₃⟩ := (k.2 U).2 hn
  exact ⟨fun d A f => (k₁ d A f).trans (by linarith), fun d A f => (k₂ d A f).trans (by linarith), fun A f => (k₃ A f).trans (by linarith)⟩
end Code
theorem codeFigures : CodeFigures := fun X M _ W₀ => ⟨Code.modelFigures X M W₀, Code.calledFigures X M W₀, Code.sharedFigures X M W₀⟩
end Vrf.Ring
