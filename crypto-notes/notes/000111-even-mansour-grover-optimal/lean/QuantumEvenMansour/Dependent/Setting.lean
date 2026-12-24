import QuantumEvenMansour.BadKeys
import QuantumEvenMansour.Dependent.Keys

/-! # The setting of Sections 11 to 13

From here on, the three hypotheses on the key schedule are used only through the following consequences. -/

namespace QuantumEvenMansour.Dependent
open Fintype (card)
variable {ρ X Key σ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Key]
  [Nonempty Key]

/-- The databases have fewer than √N entries, and there is a rule for the bad keys with error η. Also η is at least 1 / N,
and no round key takes any one value with probability more than η. -/
structure Setting (w : ℕ) (round : σ → ℕ → ρ) (key : σ → Key → ℕ → X) (t : ℕ) (η : ℝ)
    (good : Key → Database ρ X → Prop) : Prop where
  three_le : 3 ≤ w
  one_le : 1 ≤ t
  few : Few X t
  rule : IsGoodRule w round key t η good
  inv_le : 1 / card X ≤ η
  unlikely : ∀ s i, 0 < i → i < w → ∀ v, (unif Key).pr (key s · i = v) ≤ η

variable {w n t : ℕ} {η : ℝ} {round : σ → ℕ → ρ} {key : σ → Key → ℕ → X} {good : Key → Database ρ X → Prop}

theorem Setting.nonneg (setting : Setting w round key t η good) : 0 ≤ η := le_trans (by positivity) setting.inv_le

theorem Setting.pos (setting : Setting w round key t η good) : 0 < w := lt_of_lt_of_le (by norm_num) setting.three_le

/-- Cuckoo hashing provides this setting, with the paper's η times a constant. -/
theorem exists_setting [Fintype σ] [Nonempty σ] (size : card X = 2 ^ n) (ht : 1 ≤ t) (few : Few X t)
    (distinct : ∀ s, ∀ i < w, ∀ j < w, round s i = round s j → i = j) (suitable : ∀ s, Suitable w (key s)) :
    ∃ good, Setting w round key t (8000 * card σ * eta w n (card Key) t) good := by
  obtain ⟨good, rule⟩ := exists_goodRule size few distinct suitable
  obtain ⟨s⟩ := ‹Nonempty σ›
  have hn := few.one_le_bits size
  have larger : eta w n (card Key) t ≤ 8000 * card σ * eta w n (card Key) t :=
    le_mul_of_one_le_left (eta_nonneg _ _ _ _)
      (one_le_mul_of_one_le_of_one_le (by norm_num) (Nat.one_le_cast.2 Fintype.card_pos))
  exact ⟨good, {
    three_le := by have := length_of_suitable (suitable s); omega
    one_le := ht
    few := few
    rule := rule
    inv_le := (inv_card_le_eta (suitable s) size fun _ => hn).trans larger
    unlikely := fun s _ pos lt v => (pr_key_le_eta (suitable s) size hn pos lt v).trans larger }⟩

end QuantumEvenMansour.Dependent
