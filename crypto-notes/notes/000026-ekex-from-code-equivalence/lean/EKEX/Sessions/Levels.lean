import EKEX.Sessions.AllSessions

/-! # From a bound for one batch to a security level

A circuit of fewer than 2⁴³ gates cannot ask for the keys of all 2³² sessions. So the bound for one batch is needed only
from that size on. -/

noncomputable section
namespace EKEX.Implementation
variable {P : Protocol} (I : Implementation P) {n : ℕ} {eve : Strategy (Fin n → I.Transcript) n} {q : ℝ}
  {asked : Finset (Fin n)} (ordinary : eve.Ordinary q asked)
include ordinary

theorem advantage_le_one : I.advantage eve ≤ 1 := by
  have low (real : Bool) : 0 ≤ I.game eve real :=
    Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => ordinary.nonneg ..
  have high (real : Bool) : I.game eve real ≤ 1 :=
    Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => ordinary.le_one ..
  exact abs_sub_le_of_nonneg_of_le (low _) (high _) (low _) (high _)

/-- If one batch gains Eve a little less than a share 2⁻³² of `T / L`, then her advantage is at most `T / L`. -/
theorem advantage_le_div {gates L : ℝ} (hn : n ≤ 2 ^ 32) (hW : P.runs ≤ 696) (admissible : I.Admissible)
    (fails : (P.batch.pr fun B => ¬P.Accepts B) ≤ 1 / 250) (queries : q ≤ gates + 1) (requests : 2 ^ 11 * asked.card ≤ gates)
    (low : 2 ^ 43 ≤ L) (high : L ≤ 2 ^ 160)
    (bound : ∀ T : ℝ, gates ≤ T → 2 ^ 43 ≤ T → T ≤ L → ∀ C : Setting P (Fin n → I.Transcript) n,
      (P.onAccepted fun m x => |C.gain eve m x|) ≤ 99 / 100 / 2 ^ 32 * (T / L)) :
    I.advantage eve ≤ gates / L := by
  have L0 : 0 < L := by linarith
  have count : (0 : ℝ) ≤ asked.card := Nat.cast_nonneg _
  have gates0 : 0 ≤ gates := by linarith
  rcases asked.eq_empty_or_nonempty with none | some
  · exact (I.advantage_eq_zero ordinary none).trans_le (by positivity)
  rcases le_total L gates with huge | modest
  · exact (I.advantage_le_one ordinary).trans ((one_le_div L0).2 huge)
  have one : (1 : ℝ) ≤ asked.card := by exact_mod_cast Finset.card_pos.2 some
  have few : (asked.card : ℝ) ≤ 2 ^ 32 := by exact_mod_cast (asked.card_le_univ.trans (by simpa using hn) : _ ≤ 2 ^ 32)
  obtain ⟨T, above, large, below, total⟩ : ∃ T : ℝ, gates ≤ T ∧ 2 ^ 43 ≤ T ∧ T ≤ L ∧ asked.card * T ≤ 2 ^ 32 * gates := by
    rcases le_total gates (2 ^ 43) with h | h
    · exact ⟨2 ^ 43, h, le_rfl, low, by linarith⟩
    · exact ⟨gates, le_rfl, h, modest, mul_le_mul_of_nonneg_right few gates0⟩
  have T0 : 0 ≤ T := gates0.trans above
  refine (I.advantage_le ordinary hn hW admissible fails (by norm_num) (by positivity)
    (bound T above large below)).trans ?_
  have main : asked.card * (T / L) ≤ 2 ^ 32 * (gates / L) := by
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right total L0.le
  have rest : gates / 2 ^ 160 ≤ gates / L := div_le_div_of_nonneg_left gates0 L0 high
  generalize T / L = t at main ⊢
  generalize gates / L = u at main rest ⊢
  rw [div_eq_mul_inv _ (1 - _), show (1 - 1 / 250 : ℝ)⁻¹ = 250 / 249 by norm_num]
  linarith

end EKEX.Implementation
