import RefutingSat.Dense.Locks.Pads
import RefutingSat.Circuits.Sampling
import Shared.Cryptography.OneWay.Losses

/-!
# Sending a bit under any one of several noisy pads

The bit is sent `32 t` times under each of the chosen pads, and 0 is sent under the others. The receiver answers 1 if three
quarters of the copies under some pad say so. One good pad is enough for this, and the other pads do no harm as long as they
are not wrong more than half of the time.
-/

noncomputable section
namespace RefutingSat.Dense
open Complexity Cryptography Finset

variable {W E : Type} [Fintype W] {t : ℕ}

def send (t : ℕ) (pad : W → Law (E × F2)) (chosen : W → Prop) (m : F2) : Law (W → Fin (32 * t) → E × F2) :=
  Law.pi fun w => ((pad w).map fun c => (c.1, c.2 + truth (chosen w) * m)).iid _

/-- Three quarters of the copies say 1. -/
def SaysOne (read : E → F2) (copies : Fin (32 * t) → E × F2) : Prop :=
  24 * t ≤ (univ.filter fun r => (copies r).2 + read (copies r).1 = 1).card

def receive (read : W → E → F2) (text : W → Fin (32 * t) → E × F2) : F2 := truth (∃ w, SaysOne (read w) (text w))

theorem pr_saysOne {read : E → F2} {μ : Law (E × F2)} (h : noise read μ ≤ 1 / 2) :
    (μ.iid (Fin (32 * t))).pr (SaysOne read) ≤ 1 / 2 ^ t := by
  have tail := Law.hoeffding_count_upper (μ := fun _ : Fin (32 * t) => μ) (S := univ) (ε := 1 / 4)
    (E := fun _ c => c.2 + read c.1 = 1) (fun _ _ => h) (by norm_num)
  simp only [card_univ, Fintype.card_fin] at tail
  refine (Law.pr_mono _ fun c count => ?_).trans (tail.trans (exp_neg_le_one_div_two_pow ?_))
  · exact le_trans (by push_cast; linarith) (Nat.cast_le.2 count)
  · push_cast
    linarith [t.cast_nonneg (α := ℝ)]

theorem pr_not_saysOne {read : E → F2} {μ : Law (E × F2)} (h : 7 / 8 ≤ noise read μ) :
    (μ.iid (Fin (32 * t))).pr (¬SaysOne read ·) ≤ 1 / 2 ^ t := by
  have tail := Law.hoeffding_count_lower (μ := fun _ : Fin (32 * t) => μ) (S := univ) (ε := 1 / 8)
    (E := fun _ c => c.2 + read c.1 = 1) (fun _ _ => h) (by norm_num)
  simp only [card_univ, Fintype.card_fin] at tail
  refine (Law.pr_mono _ fun c count => ?_).trans (tail.trans (exp_neg_le_one_div_two_pow ?_))
  · exact le_trans (Nat.cast_le.2 (not_le.1 count).le) (by push_cast; linarith)
  · push_cast
    linarith

variable {pad : W → Law (E × F2)} {chosen : W → Prop}

/-- One chosen pad with little noise is enough to receive the bit, if no pad is wrong more than half of the time. -/
theorem receive_send {read : W → E → F2} (harmless : ∀ w, noise (read w) (pad w) ≤ 1 / 2) {w₀ : W} (used : chosen w₀)
    (good : noise (read w₀) (pad w₀) ≤ 1 / 8) (m : F2) :
    (send t pad chosen m).pr (receive read · ≠ m) ≤ Fintype.card W / 2 ^ t := by
  rcases F2.eq_zero_or_one m with rfl | rfl
  · simp only [receive, ne_eq, truth_eq_zero, not_not]
    rw [div_eq_mul_one_div]
    refine Law.pr_exists_le_card_mul_const _ fun w => (Law.pr_pi_apply _ w _).trans_le (pr_saysOne ?_)
    simpa only [noise, Law.pr_map, mul_zero, add_zero] using harmless w
  · refine (Law.pr_mono _ (E' := fun text => ¬SaysOne (read w₀) (text w₀))
      fun text ne one => ne (truth_eq_one.2 ⟨w₀, one⟩)).trans ?_
    rw [send, Law.pr_pi_apply (A := fun _ => Fin (32 * t) → E × F2) _ w₀ (¬SaysOne (read w₀) ·)]
    refine (pr_not_saysOne ?_).trans ?_
    · have flip : ∀ a b : F2, a + 1 * 1 + b = 1 ↔ ¬a + b = 1 := by decide
      simp only [noise, Law.pr_map, truth_eq_one.2 used, flip, Law.pr_not] at good ⊢
      linarith
    · gcongr
      exact Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨w₀⟩)

/-- The bit is hidden if all chosen pads leak little. -/
theorem send_hides [Fintype E] {ε : ℝ} (nonneg : 0 ≤ ε) (tight : ∀ w, chosen w → leak (pad w) ≤ ε) (m : F2) :
    Close (Fintype.card W * (32 * t * ε)) (send t pad chosen m) (send t pad chosen 0) := by
  have each (w) : Close ε ((pad w).map fun c => (c.1, c.2 + truth (chosen w) * m))
      ((pad w).map fun c => (c.1, c.2 + truth (chosen w) * 0)) := by
    by_cases h : chosen w
    · simp only [mul_zero, add_zero]
      exact (close_add_pad (pad w) _).mono (tight w h)
    · exact Close.of_eq (by simp [h]) nonneg
  exact (Close.pi fun w => (each w).iid (Fin (32 * t))).mono (by simp)

end RefutingSat.Dense
