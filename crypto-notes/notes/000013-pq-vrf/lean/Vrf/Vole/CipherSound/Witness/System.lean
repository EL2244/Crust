import Vrf.Vole.CipherSound.Witness.Crate
/-! # Theorem B for the game of Vrf.Nizk, at the crate's sets -/
noncomputable section
namespace Vrf.Vole.Cipher.Witness
open Classical Common Select Fintype Vrf.Symmetric Vrf.Symmetric.AsconVrf

set_option exponentiation.threshold 1100 in
/-- At each set of the Ascon VRF, a player of the soundness game has the chances of SoundAt, beside any side world. -/
theorem crate_system (In : Type) (u : Setting) (c : u.Crate) (w : u.Wired) (F once t) (G : Type) (RG : G → Type) (E : Env G RG) (B) :
    let P := params In u
    let x := ((ops P).system F (Outer.fixed P.R ((), fun _ _ => ())) once t).sound (Core.beside E (ideal P)) B
    (∀ h : ℕ, Law.Calls Sum.isRight B h → let N : ℝ := h + nv P + 13; x ≤ 1.03 * N / 2 ^ 128 + 18 * N ^ 2 / 2 ^ 256 + 1 / 2 ^ 1000) ∧
    ∀ a (q d h : ℕ), Quantum.Tabled E a → Qrom.Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d h B →
      let W := Core.work q d (h + nv P + 1); x ≤ W / 2 ^ 140 + sharedBound W (1.00001 / 2 ^ 128) (2 ^ 256) 12 + 1 / 2 ^ 1000 := by
  intro P x
  obtain ⟨ok, thr, b, hb, few⟩ := crate_sound In u c w
  have k := constraints In u.G.K
  have s := theoremB.2.2.1 P 0 _ _ (failing P.R rfl) _ _ _ (Outer.fixed P.R ((), fun _ _ => ())) F once t G RG E B ok few
    (flatSound P.S (rel In u.G.K) k.1 ((), fun _ _ => ()) k.2.2.1).1
  have e := err_le hb thr
  have r : (2 : ℝ) ^ (-140 : ℝ) = 1 / 2 ^ 140 := by
    rw [Real.rpow_neg zero_le_two, one_div]; exact congrArg _ (Real.rpow_natCast 2 140)
  refine ⟨fun h l => ?_, fun a q d h tab l => ?_⟩
  · intro N
    have N0 : 0 ≤ N := by positivity
    refine (s.1 h l).trans (add_le_add_left (add_le_add_left ?_ _) _)
    exact (mul_le_mul_of_nonneg_left (add_le_add e r.le) N0).trans (by
      rw [mul_comm 1.03, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (by norm_num) N0)
  · intro W
    have W0 : 0 ≤ W := sq_nonneg _
    refine (s.2 a q d h tab l).trans (add_le_add_left (add_le_add (by rw [r, mul_one_div]) ?_) _)
    change sharedBound W _ _ _ ≤ _
    unfold sharedBound; gcongr
end Vrf.Vole.Cipher.Witness
