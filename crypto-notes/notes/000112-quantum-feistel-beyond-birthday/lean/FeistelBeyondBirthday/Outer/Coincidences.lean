import FeistelBeyondBirthday.Outer.FreshEntry
import Shared.LinearAlgebra.Binomial
import Shared.LinearAlgebra.Sums

/-! # More luck than there are sets to try

The union bound of Lemmas 11.4 and 12.2. Guess the `v` entries that a set of plaintexts reads in some early rounds. There are about
`(B / v) ^ v` guesses. If a guess leaves only about `v` plaintexts, then each separate coincidence among them costs a factor of about
`v / B`. So under almost every key, no guess is followed by `2 v` separate coincidences.

The paper measures this by the rank of a graph. Forests of stars are enough here, and for them the forest bound is a short induction. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Finset Function

namespace Outer
variable {G : Type} {r : ℕ}

/-- A coincidence is a round that sends one plaintext, the mover, to the entry that its partner reads next. -/
abbrev Coincidence (G : Type) := ℕ × (G × G) × (G × G)

abbrev Coincidence.round (c : Coincidence G) : ℕ := c.1
abbrev Coincidence.mover (c : Coincidence G) : G × G := c.2.1
abbrev Coincidence.partner (c : Coincidence G) : G × G := c.2.2

variable [AddCommGroup G]

/-- The coincidences in `C` all occur, and each mover gets there from an entry of its own. -/
structure Separate (key : Fin r → G → G) (C : Finset (Coincidence G)) : Prop where
  occur : ∀ c ∈ C, entry key (c.round + 1) c.mover = entry key (c.round + 1) c.partner
  no_partner : ∀ c ∈ C, ∀ d ∈ C, d.round = c.round → entry key d.round d.partner ≠ entry key c.round c.mover
  no_mover : ∀ c ∈ C, ∀ d ∈ C, d.round = c.round → entry key d.round d.mover = entry key c.round c.mover → d = c

theorem Separate.subset {key : Fin r → G → G} {C C' : Finset (Coincidence G)} (h : Separate key C) (sub : C' ⊆ C) :
    Separate key C' :=
  ⟨fun c hc => h.occur c (sub hc), fun c hc d hd => h.no_partner c (sub hc) d (sub hd),
    fun c hc d hd => h.no_mover c (sub hc) d (sub hd)⟩

variable [DecidableEq G]

/-- The other coincidences do not depend on the entry of the last mover. -/
theorem Separate.overwrite_last {key : Fin r → G → G} {c : Coincidence G} {C : Finset (Coincidence G)}
    (h : Separate key (insert c C)) (hc : c ∉ C) (last : ∀ d ∈ C, d.round ≤ c.round) (w : G) :
    Separate (overwrite c.round c.mover key w) C := by
  have rest := h.subset (subset_insert c C)
  refine ⟨fun d hd => ?_, fun d hd d' hd' => ?_, fun d hd d' hd' => ?_⟩
  · obtain lt | eq := (last d hd).lt_or_eq
    · rw [entry_overwrite_of_le lt, entry_overwrite_of_le lt]
      exact rest.occur d hd
    · have partner := h.no_partner c (mem_insert_self c C) d (mem_insert_of_mem hd) eq
      have mover := mt (h.no_mover c (mem_insert_self c C) d (mem_insert_of_mem hd) eq) fun e => hc (e ▸ hd)
      rw [eq] at partner mover
      rw [entry_overwrite_of_ne mover, entry_overwrite_of_ne partner, rest.occur d hd]
  · rw [entry_overwrite_of_le (last d hd), entry_overwrite_of_le (last d' hd')]
    exact rest.no_partner d hd d' hd'
  · rw [entry_overwrite_of_le (last d hd), entry_overwrite_of_le (last d' hd')]
    exact rest.no_mover d hd d' hd'

variable [Fintype G]

/-- **Each separate coincidence costs a factor `B`**, even given an event `E` that does not depend on the tables involved. -/
theorem pr_separate_le {E : (Fin r → G → G) → Prop} (C : Finset (Coincidence G)) (hr : ∀ c ∈ C, c.round < r)
    (hE : ∀ c ∈ C, ∀ key w, E key → E (overwrite c.round c.mover key w)) :
    ((unif (Fin r → G → G)).pr fun key => E key ∧ Separate key C) ≤ (unif (Fin r → G → G)).pr E / Fintype.card G ^ #C := by
  induction C using Finset.induction_on_max_value (Coincidence.round (G := G)) with
  | empty => simpa using Law.pr_mono _ fun _ => And.left
  | insert c C hc last ih =>
    have ih := ih (fun d hd => hr d (mem_insert_of_mem hd)) fun d hd => hE d (mem_insert_of_mem hd)
    have mem := mem_insert_self c C
    rw [card_insert_of_notMem hc, pow_succ, ← div_div]
    refine le_trans ?_ (div_le_div_of_nonneg_right ih (Nat.cast_nonneg _))
    refine pr_le_of_fresh (hr c mem) c.mover (fun key w h => ⟨hE c mem key w h.1, h.2.overwrite_last hc last w⟩) fun key w h h' => ?_
    rw [h.2.occur c mem, h'.2.occur c mem, entry_overwrite_of_ne (h.2.no_partner c mem c mem rfl)]

/-- A guess `L` is a set of pairs of a round and an entry. These are the plaintexts that stay inside it, in all of its rounds. -/
def confined (key : Fin r → G → G) (L : Finset (ℕ × G)) : Finset (G × G) := {x | ∀ e ∈ L, (e.1, entry key e.1 x) ∈ L}

/-- The coincidences that the plaintexts inside `L` could have in later rounds. -/
def candidates (key : Fin r → G → G) (L : Finset (ℕ × G)) : Finset (Coincidence G) :=
  {h ∈ range r | ∀ e ∈ L, e.1 ≤ h} ×ˢ confined key L ×ˢ confined key L

theorem confined_overwrite {L : Finset (ℕ × G)} {h : ℕ} (later : ∀ e ∈ L, e.1 ≤ h) (x : G × G) (key : Fin r → G → G) (w : G) :
    confined (overwrite h x key w) L = confined key L :=
  filter_congr fun _ _ => forall₂_congr fun e he => by rw [entry_overwrite_of_le (later e he)]

/-- The chance of `n` separate coincidences after one guess that leaves at most `M` plaintexts. -/
theorem pr_lucky_guess_le (L : Finset (ℕ × G)) (M : ℝ) (n : ℕ) :
    ((unif (Fin r → G → G)).pr fun key => #(confined key L) ≤ M ∧ ∃ C ⊆ candidates key L, #C = n ∧ Separate key C) ≤
      (Real.exp 1 * (r * M ^ 2) / n) ^ n / Fintype.card G ^ n := by
  let families : Finset (Finset (Coincidence G)) := ({h ∈ range r | ∀ e ∈ L, e.1 ≤ h} ×ˢ univ).powersetCard n
  let possible (C : Finset (Coincidence G)) (key : Fin r → G → G) : Prop := #(confined key L) ≤ M ∧ C ⊆ candidates key L
  have few (key : Fin r → G → G) : #{C ∈ families | possible C key} ≤ (Real.exp 1 * (r * M ^ 2) / n) ^ n := by
    by_cases small : #(confined key L) ≤ M
    · have size : (#(candidates key L) : ℝ) ≤ r * M ^ 2 := by
        simp only [candidates, card_product, Nat.cast_mul, ← sq, Nat.cast_pow]
        gcongr
        exact (card_filter_le _ _).trans (card_range r).le
      calc (#{C ∈ families | possible C key} : ℝ) ≤ #((candidates key L).powersetCard n) :=
            Nat.cast_le.2 (card_le_card fun C hC =>
              mem_powersetCard.2 ⟨(mem_filter.1 hC).2.2, (mem_powersetCard.1 (mem_filter.1 hC).1).2⟩)
        _ ≤ _ := by rw [card_powersetCard]; exact (Nat.choose_le_exp_mul_div_pow _ _).trans (by gcongr)
    · rw [filter_false_of_mem fun C _ (h : possible C key) => small h.1, card_empty, Nat.cast_zero]
      positivity
  calc _ ≤ (unif (Fin r → G → G)).pr fun key => ∃ C ∈ families, possible C key ∧ Separate key C :=
        Law.pr_mono _ fun key ⟨small, C, sub, size, separate⟩ =>
          ⟨C, mem_powersetCard.2 ⟨sub.trans (product_subset_product_right (subset_univ _)), size⟩, ⟨small, sub⟩, separate⟩
    _ ≤ ∑ C ∈ families, (unif (Fin r → G → G)).pr (possible C) / Fintype.card G ^ n := by
        refine (Law.pr_exists_mem_le _ _ _).trans (sum_le_sum fun C hC => ?_)
        obtain ⟨sub, size⟩ := mem_powersetCard.1 hC
        have later (c) (hc : c ∈ C) := mem_filter.1 (mem_product.1 (sub hc)).1
        refine size ▸ pr_separate_le C (fun c hc => mem_range.1 (later c hc).1) fun c hc key w h => ?_
        simpa only [possible, candidates, confined_overwrite (later c hc).2] using h
    _ ≤ _ := by
        rw [← sum_div, ← Law.ex_card_filter]
        exact div_le_div_of_nonneg_right (Law.ex_le_const _ few) (by positivity)

/-- No guess of `v` entries, with `J ≤ v ≤ V`, both leaves at most `Δ v` plaintexts and is followed by `2 v` separate coincidences. -/
def FewCoincidences (key : Fin r → G → G) (Δ : ℝ) (J : ℕ) (V : ℝ) : Prop :=
  ∀ L ⊆ range r ×ˢ (univ : Finset G), J ≤ #L → #L ≤ V → #(confined key L) ≤ Δ * #L →
    ∀ C ⊆ candidates key L, Separate key C → #C < 2 * #L

theorem FewCoincidences.anti {key : Fin r → G → G} {Δ Δ' V : ℝ} {J : ℕ} (h : FewCoincidences key Δ J V) (hΔ : Δ' ≤ Δ) :
    FewCoincidences key Δ' J V := fun L hL low high small =>
  h L hL low high (small.trans (mul_le_mul_of_nonneg_right hΔ (Nat.cast_nonneg _)))

theorem pr_not_fewCoincidences_le {Δ V y : ℝ} {J : ℕ} (hJ : 0 < J) (hV : 0 ≤ V)
    (hy : (Real.exp 1 * r) ^ 3 * Δ ^ 4 * V / Fintype.card G ≤ y) (half : y ≤ 1 / 2) :
    ((unif (Fin r → G → G)).pr fun key => ¬FewCoincidences key Δ J V) ≤ 2 * y ^ J := by
  have hB : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  calc _ ≤ (unif (Fin r → G → G)).pr fun key => ∃ v ∈ Icc J ⌊V⌋₊, ∃ L ∈ (range r ×ˢ (univ : Finset G)).powersetCard v,
        #(confined key L) ≤ Δ * v ∧ ∃ C ⊆ candidates key L, #C = 2 * v ∧ Separate key C := by
        refine Law.pr_mono _ fun key bad => ?_
        simp only [FewCoincidences, not_forall, not_lt] at bad
        obtain ⟨L, hL, low, high, small, C, hC, separate, many⟩ := bad
        obtain ⟨C', sub, size⟩ := exists_subset_card_eq many
        exact ⟨#L, mem_Icc.2 ⟨low, Nat.le_floor high⟩, L, mem_powersetCard.2 ⟨hL, rfl⟩, small, C', sub.trans hC, size,
          separate.subset sub⟩
    _ ≤ ∑ v ∈ Icc J ⌊V⌋₊, y ^ v := by
        refine (Law.pr_exists_mem_le _ _ _).trans (sum_le_sum fun v hv => ?_)
        have pos : (0 : ℝ) < v := Nat.cast_pos.2 (hJ.trans_le (mem_Icc.1 hv).1)
        have high : (v : ℝ) ≤ V := (Nat.le_floor_iff hV).1 (mem_Icc.1 hv).2
        refine (Law.pr_exists_mem_le_card_mul _ _ fun L _ => pr_lucky_guess_le L _ _).trans ?_
        rw [card_powersetCard, card_product, card_range, card_univ]
        refine (mul_le_mul_of_nonneg_right (Nat.choose_le_exp_mul_div_pow _ _) (by positivity)).trans ?_
        rw [← div_pow, pow_mul, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) (le_trans ?_ hy) v
        calc _ = (Real.exp 1 * r) ^ 3 * Δ ^ 4 * (v / 4) / Fintype.card G := by push_cast; field_simp; ring
          _ ≤ _ := by gcongr; linarith
    _ ≤ _ := Real.sum_pow_le_two_mul_pow (le_trans (by positivity) hy) half fun v hv => (mem_Icc.1 hv).1

end Outer

end FeistelBeyondBirthday
