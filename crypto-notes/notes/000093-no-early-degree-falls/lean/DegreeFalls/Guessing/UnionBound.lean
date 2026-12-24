import DegreeFalls.Guessing.Case
import DegreeFalls.SecondExample
import DegreeFalls.SecondExample.Monotone
import Shared.Probability.Basic

/-!
# A union bound over all guesses (Section 11.2)

Proposition 10.3 concerns one choice of the free and the marked variables. Its probability of failure halves with each
spare form, so a few more spare forms pay for all choices of given sizes. By Lemma 10.2, larger sets follow.
-/

namespace DegreeFalls.MinRank
open Finset

variable {M K r t : ℕ} {c : Case}

/-- The forms meet the demand of the case, whichever variables are guessed. -/
def Case.Holds (c : Case) (f : Bilinears M K r) : Prop :=
  ∀ ⦃X X' : Finset (Fin K)⦄ ⦃Y Y' : Finset (Fin r)⦄, X' ⊆ X → Y' ⊆ Y → K ≤ #X + c.w → r ≤ #Y + c.w →
    c.k = 0 ∨ K ≤ #X' + c.x → c.l = 0 ∨ r ≤ #Y' + c.y → Reg f X X' Y Y' c.k c.a c.l c.b

/-! ## The choices of given sizes -/

/-- The choices of `m` free variables among `K`, and of `m'` unmarked ones among these. -/
def choices (K m m' : ℕ) : Finset (Σ _ : Finset (Fin K), Finset (Fin K)) :=
  (powersetCard m univ).sigma (powersetCard m')

theorem mem_choices {m m' : ℕ} {p : Σ _ : Finset (Fin K), Finset (Fin K)} :
    p ∈ choices K m m' ↔ #p.1 = m ∧ p.2 ⊆ p.1 ∧ #p.2 = m' := by
  simp [choices, mem_powersetCard]

theorem card_choices (K w x k : ℕ) : #(choices K (K - w) (unmarked K w x k)) = numChoices K w x k := by
  rw [choices, card_sigma, sum_congr rfl fun X hX => by rw [card_powersetCard, (mem_powersetCard.1 hX).2], numChoices,
    ← Nat.sub_sub_eq_min, Nat.choose_symm (K.sub_le w), Nat.choose_symm (n := K - w) (by grind [unmarked])]
  simp

/-- Any guess within the bounds leaves room for a choice of exactly the sizes of the case. -/
theorem exists_choice {X X' : Finset (Fin K)} {w x : ℕ} (k : ℕ) (sub : X' ⊆ X) (free : K ≤ #X + w)
    (marks : k = 0 ∨ K ≤ #X' + x) : ∃ p ∈ choices K (K - w) (unmarked K w x k), p.1 ⊆ X ∧ (k = 0 ∨ p.2 ⊆ X') := by
  unfold unmarked
  split_ifs with zero
  · obtain ⟨X₀, sub₀, card₀⟩ := exists_subset_card_eq (s := X) (n := K - w) (by omega)
    exact ⟨⟨X₀, X₀⟩, mem_choices.2 ⟨card₀, Subset.rfl, card₀⟩, sub₀, .inl zero⟩
  · obtain ⟨X₁, sub₁, card₁⟩ := exists_subset_card_eq (s := X') (n := K - max w x) (by omega)
    obtain ⟨X₀, sub₁₀, sub₀, card₀⟩ := exists_subsuperset_card_eq (sub₁.trans sub) (n := K - w) (by omega) (by omega)
    exact ⟨⟨X₀, X₁⟩, mem_choices.2 ⟨card₀, sub₁₀, card₁⟩, sub₀, .inr sub₁⟩

/-! ## The union bound -/

/-- The sufficient condition (10.2) holds with so many spare forms that `t` are left after the union bound. -/
def Case.HasMargin (c : Case) (M K r t : ℕ) : Prop :=
  ∃ s, c.weight K r * 2 ^ t ≤ 2 ^ s ∧ M + s < K * r ∧
    Sufficient (M + s) (K - c.w) (unmarked K c.w c.x c.k) (r - c.w) (unmarked r c.w c.y c.l) c.k c.a c.l c.b

/-- A case with a margin of `t` forms fails with probability at most `2⁻ᵗ`. -/
theorem Case.HasMargin.pr_not_holds_le (margin : c.HasMargin M K r t) :
    (unif (Bilinears M K r)).pr (fun f => ¬ c.Holds f) ≤ 1 / 2 ^ t := by
  obtain ⟨s, spare, few, condition⟩ := margin
  let all := choices K (K - c.w) (unmarked K c.w c.x c.k) ×ˢ choices r (r - c.w) (unmarked r c.w c.y c.l)
  calc (unif (Bilinears M K r)).pr (fun f => ¬ c.Holds f)
    _ ≤ (unif (Bilinears M K r)).pr fun f => ∃ p ∈ all, ¬ Reg f p.1.1 p.1.2 p.2.1 p.2.2 c.k c.a c.l c.b := by
      refine Law.pr_mono _ fun f => ?_
      contrapose!
      intro reg X X' Y Y' subX subY freeX freeY marksX marksY
      obtain ⟨p, hp, hX, hX'⟩ := exists_choice c.k subX freeX marksX
      obtain ⟨q, hq, hY, hY'⟩ := exists_choice c.l subY freeY marksY
      exact (reg (p, q) (mem_product.2 ⟨hp, hq⟩)).mono hX hX' hY hY'
    _ ≤ #all * (minorsSize (K - c.w) (r - c.w) c.k c.a c.l c.b / 2 ^ s : ℝ) := by
      refine Law.pr_exists_mem_le_card_mul _ _ fun p hp => ?_
      obtain ⟨hm, subX, hm'⟩ := mem_choices.1 (mem_product.1 hp).1
      obtain ⟨hn, subY, hn'⟩ := mem_choices.1 (mem_product.1 hp).2
      rw [← hm, ← hn, ← hm', ← hn'] at condition
      rw [← hm, ← hn]
      exact pr_not_reg_le subX subY few condition
    _ = c.weight K r / 2 ^ s := by
      rw [card_product, card_choices, card_choices, ← mul_div_assoc, ← Nat.cast_mul, Case.weight]
    _ ≤ 1 / 2 ^ t := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast spare

/-- A further margin of `e` forms pays for `2ᵉ` cases. -/
theorem pr_not_all_hold_le {cases : List Case} {e : ℕ} (few : cases.length ≤ 2 ^ e)
    (margin : ∀ c ∈ cases, c.HasMargin M K r (t + e)) :
    (unif (Bilinears M K r)).pr (fun f => ¬ ∀ c ∈ cases, c.Holds f) ≤ 1 / 2 ^ t :=
  calc (unif (Bilinears M K r)).pr (fun f => ¬ ∀ c ∈ cases, c.Holds f)
    _ ≤ (unif (Bilinears M K r)).pr fun f => ∃ i, ¬ (cases.get i).Holds f :=
      Law.pr_mono _ fun f => by simp [List.mem_iff_get]
    _ ≤ Fintype.card (Fin cases.length) * (1 / 2 ^ (t + e)) :=
      Law.pr_exists_le_card_mul_const _ fun i => (margin _ (cases.get_mem i)).pr_not_holds_le
    _ ≤ 2 ^ e * (1 / 2 ^ (t + e)) := by
      rw [Fintype.card_fin]
      gcongr
      exact_mod_cast few
    _ = 1 / 2 ^ t := by
      rw [pow_add]
      field_simp

end DegreeFalls.MinRank
