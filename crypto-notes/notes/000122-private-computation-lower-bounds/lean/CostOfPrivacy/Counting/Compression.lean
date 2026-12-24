import CostOfPrivacy.Counting.AlmostAll
import CostOfPrivacy.Counting.Codes
import Shared.Probability.Concentration.Hoeffding

/-!
# A random table cannot be compressed (Lemma 5.1)

Every lower bound ends here. A decoder, which knows neither the function nor the protocol, turns a description into
some entries of a truth table. Few functions have a description that is shorter than the entries that it gets right.
-/

noncomputable section

namespace CostOfPrivacy

open Finset

variable {U Δ : Type} [Fintype U]

/-- What a decoder declares: `T u b` says that the function has the value `b` at `u`. -/
abbrev Table (U : Type) := U → Bit → Prop

open Classical in
/-- The inputs at which some value is declared. -/
def filled (T : Table U) : Finset U := {u | ∃ b, T u b}

open Classical in
/-- The inputs at which a wrong value is declared. -/
def wrong (T : Table U) (f : U → Bit) : Finset U := {u | ∃ b, T u b ∧ b ≠ f u}

@[simp] theorem mem_filled {T : Table U} {u : U} : u ∈ filled T ↔ ∃ b, T u b := by simp [filled]

@[simp] theorem mem_wrong {T : Table U} {f : U → Bit} {u : U} : u ∈ wrong T f ↔ ∃ b, T u b ∧ b ≠ f u := by simp [wrong]

/-- When at most a fraction `ρ` of the entries are wrong, each entry is worth `κ` bits. -/
def Worth (ρ κ : ℝ) : Prop :=
  ∀ (U : Type) [Fintype U] (T : Table U),
    (unif (U → Bit)).pr (fun f => #(wrong T f) ≤ ρ * #(filled T)) ≤ 2 ^ (-(κ * #(filled T)))

theorem pr_bit_eq (b : Bit) : (unif Bit).pr (· = b) = 1 / 2 := by simp [pr_unif_eq]

theorem exp_neg_le_two_rpow {x : ℝ} (h : 0 ≤ x) : Real.exp (-x) ≤ 2 ^ (-x) := by
  rw [Real.rpow_def_of_pos two_pos, Real.exp_le_exp]
  nlinarith [Real.log_two_lt_one]

/-- A correct entry is worth one bit. -/
theorem worth_exact : Worth 0 1 := by
  intro U _ T
  calc _ ≤ (unif (U → Bit)).pr fun f => ∀ u ∈ filled T, ∀ b, T u b → b = f u := by
        refine Law.pr_mono _ fun f h u _ b hb => by_contra fun ne => ?_
        have : (0 : ℝ) < #(wrong T f) := Nat.cast_pos.2 (card_pos.2 ⟨u, mem_wrong.2 ⟨b, hb, ne⟩⟩)
        linarith
    _ ≤ ∏ _u ∈ filled T, (1 / 2 : ℝ) := by
        rw [unif_fun, Law.pr_pi_forall_mem _ _ fun u c => ∀ b, T u b → b = c]
        refine prod_le_prod₀ (fun _ _ => Law.pr_nonneg _ _) fun u hu => ?_
        obtain ⟨b, hb⟩ := mem_filled.1 hu
        exact (Law.pr_mono _ fun c h => (h b hb).symm).trans (pr_bit_eq b).le
    _ = _ := by rw [prod_const, one_mul, Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, inv_pow]

/-- Entries of which a little more than half are correct are still worth something, by Hoeffding's inequality. -/
theorem worth_noisy {γ : ℝ} (pos : 0 < γ) (le : γ ≤ 1) : Worth (1 / (2 + γ)) (γ ^ 2 / 18) := by
  classical
  intro U _ T
  have gap : 1 / (2 + γ) ≤ 1 / 2 - γ / 6 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have half : ∀ u ∈ filled T, 1 / 2 ≤ (unif Bit).pr fun c => ∃ b, T u b ∧ b ≠ c := fun u hu => by
    obtain ⟨b, hb⟩ := mem_filled.1 hu
    refine le_trans ?_ (Law.pr_mono _ (E := fun c => ¬c = b) fun c h => ⟨b, hb, Ne.symm h⟩)
    rw [Law.pr_not, pr_bit_eq]; norm_num
  rw [unif_fun]
  refine (Law.pr_mono _ fun f h => ?_).trans <|
    (Law.hoeffding_count_lower (ε := γ / 6) _ (filled T) _ half (by positivity)).trans ?_
  · calc _ ≤ (#(wrong T f) : ℝ) := Nat.cast_le.2 (card_le_card fun u hu => mem_wrong.2 (mem_filter.1 hu).2)
      _ ≤ _ := h.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg _))
  · refine le_of_eq_of_le ?_ (exp_neg_le_two_rpow (by positivity))
    congr 1; ring

/-- **Few functions can be compressed.** At most a `2 ^ (-saving)` fraction have a description whose entries are
mostly right and are worth `saving` bits more than its length. -/
theorem Worth.incompressible {ρ κ : ℝ} (worth : Worth ρ κ) {len : Δ → ℝ} (code : IsCode len) (decode : Δ → Table U)
    (saving : ℝ) :
    (unif (U → Bit)).pr (fun f => ∃ d, #(wrong (decode d) f) ≤ ρ * #(filled (decode d)) ∧
      len d + saving ≤ κ * #(filled (decode d))) ≤ 2 ^ (-saving) := by
  refine code.pr_exists_le _ (by positivity) fun d => ?_
  by_cases short : len d + saving ≤ κ * #(filled (decode d))
  · rw [← Real.rpow_add two_pos]
    exact (Law.pr_mono _ fun f h => h.1).trans <|
      (worth U (decode d)).trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
  · rw [Law.pr_eq_zero _ fun f h => short h.2]; positivity

/-- The same for decoders that make no mistakes. -/
theorem incompressible {len : Δ → ℝ} (code : IsCode len) (decode : Δ → Table U) (saving : ℝ) :
    (unif (U → Bit)).pr (fun f => ∃ d, (∀ u b, decode d u b → b = f u) ∧ len d + saving ≤ #(filled (decode d))) ≤
      2 ^ (-saving) := by
  refine (Law.pr_mono _ fun f ⟨d, right, short⟩ => ⟨d, ?_, by rwa [one_mul]⟩).trans
    (worth_exact.incompressible code decode saving)
  rw [eq_empty_of_forall_notMem (s := wrong (decode d) f) fun u hu =>
    let ⟨b, hb, ne⟩ := mem_wrong.1 hu; ne (right u b hb)]
  simp

end CostOfPrivacy
