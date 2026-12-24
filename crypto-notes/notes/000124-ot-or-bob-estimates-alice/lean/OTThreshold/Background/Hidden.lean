import OTThreshold.Background.Predictors

/-! # Hidden bits

A bit is hidden when no efficient guess of it is noticeably better than a coin. Definition 9.2 asks instead that no predictor
be noticeably correlated with its sign. The two say the same, since a predictor's value can be the mean of a random guess. -/

noncomputable section
namespace OTThreshold
open Complexity Cryptography Filter

variable {I : Set ℕ}

section
variable {V V' : ℕ → Type} [∀ κ, Coded (V κ)] [∀ κ, Coded (V' κ)] {μ : ∀ κ, Law (V κ × F2)}

/-- The correlation of the guess `D` with the sign. -/
def guessCorrelation {V : Type} (μ : Law (V × F2)) (D : V → Law F2) : ℝ := μ.ex fun p => bitSign p.2 * (D p.1).ex bitSign

theorem guessCorrelation_eq {V : Type} (μ : Law (V × F2)) (D : V → Law F2) :
    guessCorrelation μ D = 2 * ((μ.ex fun p => (D p.1).pr (· = p.2)) - 1 / 2) := by
  have each (p : V × F2) : bitSign p.2 * (D p.1).ex bitSign = 2 * (D p.1).pr (· = p.2) - 1 := by
    rw [mul_comm, ← Law.ex_mul_const, Law.ex_bitSign_mul]
  simp only [guessCorrelation, each, Law.ex_sub, Law.ex_const_mul, Law.ex_const]
  ring

theorem hidden_iff_guessCorrelation :
    Hidden I μ ↔ ∀ D : ∀ κ, V κ → Law F2, PPT D → NegligibleOn I fun κ => guessCorrelation (μ κ) (D κ) := by
  simp only [guessCorrelation_eq]
  exact forall₂_congr fun D _ => ⟨fun h => h.const_mul 2, fun h => (h.const_mul 2⁻¹).congr fun _ => by ring⟩

/-- Seeing an efficient function of the view does not help. -/
theorem Hidden.map (h : Hidden I μ) {g : ∀ κ, V κ → V' κ} (hg : Efficient g) :
    Hidden I fun κ => (μ κ).map fun p => (g κ p.1, p.2) :=
  fun D hD => h (fun κ v => D κ (g κ v)) (by efficient [hD.call, hg.call])

end

/-- The wording of Definition 9.2. -/
theorem hidden_iff {V : Type} [Coded V] {μ : ℕ → Law (V × F2)} :
    Hidden I μ ↔ ∀ f : Predictor V, NegligibleOn I fun κ => f.ex κ (μ κ) fun y t => y * t := by
  simp only [hidden_iff_guessCorrelation, guessCorrelation, Predictor.ex_mul]
  refine ⟨fun h f => ?_, fun h D hD => by simpa using h (.ofTest hD)⟩
  have rounding : NegligibleOn I fun κ => ((μ κ).ex fun p => bitSign p.2 * f.mean κ p.1) -
      (μ κ).ex fun p => bitSign p.2 * (f.toTest κ p.1).ex bitSign :=
    (NegligibleOn.div_two_pow 2).trans_abs_le fun κ => (Law.abs_ex_sub_le_const _ fun p => by
      rw [← mul_sub, abs_mul, abs_bitSign, one_mul, abs_sub_comm]
      exact f.abs_ex_toTest_sub_le κ p.1).trans (le_abs_self _)
  exact (rounding.add (h _ f.ppt_toTest)).congr fun _ => sub_add_cancel ..

/-- An OT protocol is a `(0, 0, 0)`-weak OT protocol. -/
theorem IsOTOn.isWeakOTOn {π : ℕ → Protocol Sent Received} (h : IsOTOn I fun κ => (π κ).source) : IsWeakOTOn I π 0 0 0 where
  sender f := ((hidden_iff (V := View Unit)).1 h.sender f).limsupLE
  receiver f := ((hidden_iff (V := View Unit × F2)).1 h.receiver f).limsupLE
  error := h.error.limsupLE

end OTThreshold
