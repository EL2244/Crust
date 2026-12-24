import Vrf.Core.Statement.Real
import Vrf.Ring.Quantum.MainHeadline
import Vrf.Ring.Quantum.MainAnyKey
import Vrf.Ring.Witness.Hashed
import Vrf.Ring.Proof.Paths.Listed
/-! # The Ascon ring VRF in all games on rings -/
noncomputable section
namespace Vrf.Core.Designs
open Classical Common Quantum Vrf.Ideal Vrf.Ring Vrf.Ring.Scheme
open Vrf.Qrom (all Counted)
set_option exponentiation.threshold 800
theorem work_top {q d c W : ℝ} (hq : 0 ≤ q * d) (hc : 0 ≤ c) (h : 2 * c + 8 * (q * d) ≤ W) : work q d c ≤ W := by
  have a := Real.sq_sqrt hq; have b := Real.sq_sqrt hc
  unfold work; nlinarith [sq_nonneg (√c - 2 * √(q * d))]
theorem root_le {W a b : ℝ} (h : W ≤ a) (e : a / 2 ^ 128 ≤ b ^ 2) (b0 : 0 ≤ b) : √(W / 2 ^ 128) ≤ b :=
  Real.sqrt_le_iff.2 ⟨b0, (div_le_div_of_nonneg_right h (by positivity)).trans e⟩
section
variable {X G : Type} [Fintype X] {RG : G → Type} {E : Env G RG} (tb : Tabled E all)
include tb
theorem twins_of {x ε ε' : ℝ} {B} (h : x ≤ ε' + twin (Setup.F X asconWorld) E B) (e : ε' ≤ ε)
    (l : Lists B all 1 (2 ^ 32) (2 ^ 32) (2 ^ 64) (2 ^ 32 * 1024)) : UpToTwins E x ε B := by
  have := (landsIdeal X G RG E (2 ^ 32) (2 ^ 32) (2 ^ 64) (2 ^ 32 * 1024) tb).2 B
  refine ⟨by rw [← this.1]; linarith, (this.2 l).trans ?_⟩
  exact (div_le_div_of_nonneg_right (work_top (W := 2 ^ 68) (by positivity) (by positivity) (by norm_num)) (by positivity)).trans (by norm_num)
theorem telling_of {U h n v : ℕ} {x ε ε' : ℝ} {D : Teller _ RG U KeyBits (Option X) Block Prop}
    (hx : x ≤ ε' + tell (Setup.F X asconWorld) E D) (e : ε' ≤ ε) (hU : U ≤ 2 ^ 29) (hh : h ≤ 2 ^ 65) (hn : n ≤ 2 ^ 32 + 1)
    (f : D.Fits all 1 (2 ^ 32) (2 ^ 32) h v) (o : Law.Calls (Tell.off none) D n) : UpToTelling E x ε D := by
  have := (landsIdeal X G RG E (2 ^ 32) (2 ^ 32) h n tb).1 U v D
  refine ⟨by rw [← this.1]; linarith, (this.2 hU (by omega) f o).trans ?_⟩
  have a : (h : ℝ) ≤ 2 ^ 65 := by exact_mod_cast hh
  have b : (n : ℝ) ≤ 2 ^ 32 + 1 := by exact_mod_cast hn
  have m : max (((2 ^ 32 : ℕ) : ℝ)) (n + 1) ≤ 2 ^ 33 := max_le (by norm_num) (by linarith)
  have w : work ((2 ^ 32 : ℕ) : ℝ) (max ((2 ^ 32 : ℕ) : ℝ) (n + 1)) h ≤ 2 ^ 69 := work_top (by positivity) (by positivity) (by push_cast at m ⊢; nlinarith)
  have := root_le (W := 8 * _) (a := 2 ^ 72) (b := 1 / 2 ^ 28) ((mul_le_mul_of_nonneg_left w (by norm_num)).trans (by norm_num)) (by norm_num) (by positivity)
  exact (add_le_add_left this _).trans (by norm_num)
end
theorem asconRing : AsconRing := fun X M _ x m => ⟨Vrf.Ring.outputs_exist .., fun u => ⟨?_, fun _ _ _ => trivial, fun L hL U hU => ?_⟩⟩ where finally
  · have : Nonempty (ascon X M u).T.Path := ⟨(0 : Fin 1024)⟩
    refine ⟨Scheme.listed _ (named _ Block 1024), rfl, fun l v => ?_⟩
    simp only [Scheme.listed]; cases (Ring.table _ Block 1024).spelled l <;> trivial
  · obtain ⟨G, -, B⟩ := calledQuantumAt 128 X M asconWorld u L x m hL.1 hL.2
    have cY : Fintype.card (Fin (2 ^ 256)) = 2 ^ 256 := Fintype.card_fin _
    obtain ⟨b₁, -, k₀, b₂, b₃, b₄⟩ := B rfl (2 ^ 32) (by norm_num) (Fin (2 ^ 256)) U (2 ^ 32) (2 ^ 32) (2 ^ 64) cY hU
    have tb₀ := Lifting.tabled_random (ascon X M u).ν all
    have tb := Owned.side_tabled (Y := Fin (2 ^ 256)) _ tb₀
    generalize hV : work _ _ _ = V at b₂
    rw [hV] at b₃ b₄
    generalize hW : work _ _ _ = W at b₁
    rw [hW] at b₃ b₄
    have w0 : 0 ≤ W := hW ▸ sq_nonneg _
    have w : W ≤ 2 ^ 68 := hW ▸ work_top (by positivity) (by positivity) (by norm_num)
    have v : V ≤ 2 ^ 68 := hV ▸ work_top (by positivity) (by positivity) (by norm_num)
    have sq : W ^ 2 / 2 ^ 256 ≤ 1 / 2 ^ 120 := (div_le_div_of_nonneg_right (pow_le_pow_left₀ w0 w 2) (by positivity)).trans (by norm_num)
    have s : soundErr 13 W + W ^ 2 / 2 ^ 256 ≤ 1 / 2 ^ 26 := le_trans (add_le_add (soundErr_mono w0 (w.trans (by norm_num)) 13)
      (sq.trans (by norm_num))) Top.soundFigures.1
    have z : (2 + 3 * √((2 ^ 32 : ℕ) : ℝ)) * √(V / 2 ^ 128) ≤ (2 + 3 * 2 ^ 16) * (1 / 2 ^ 30) :=
      mul_le_mul (by rw [show ((2 ^ 32 : ℕ) : ℝ) = (2 ^ 16) ^ 2 by norm_num, Real.sqrt_sq (by positivity)])
        (root_le v (by norm_num) (by positivity)) (Real.sqrt_nonneg _) (by positivity)
    refine ⟨G _ U, fun A a c => ?_, fun D p A p0 hD c => ?_, fun A a => ?_, fun A a => ?_, k₀, fun A a => ?_⟩
    · obtain ⟨l, e, f⟩ := b₁ A a c
      exact ⟨l, fun p => twins_of tb (e p) s l, twins_of tb f s l⟩
    · exact (qHits _ _ _ _ _ _ _ L _ D p A _ _ _ tb₀ p0 hD c).trans
        (mul_le_mul_of_nonneg_right (work_top (by positivity) (by positivity) (by norm_num)) p0)
    · exact ⟨(b₃ A a).1, telling_of tb (b₃ A a).2 (by norm_num at z s ⊢; linarith) hU (by omega) (by omega) (b₃ A a).1.1 (b₃ A a).1.2⟩
    · exact ⟨(b₄ A a).1, telling_of tb (b₄ A a).2 (by norm_num at z s sq ⊢; linarith) hU (by omega) (by omega) (b₄ A a).1.1 (b₄ A a).1.2⟩
    · exact ⟨(b₂ A a).1, telling_of tb (b₂ A a).2 (by norm_num at z ⊢; linarith) hU (by omega) (by omega) (b₂ A a).1.1 (b₂ A a).1.2⟩
end Vrf.Core.Designs
