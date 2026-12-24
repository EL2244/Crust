import RefutingSat.Dense.Tests.Layers
import RefutingSat.Circuits.Sampling

/-!
# Drawing from a list whose length is only roughly known

Number the elements that have a property, and take the one with a uniform number below `M`, if there is one. As long as
there are at most `M`, each is drawn with probability exactly `1 / M`.
-/

noncomputable section
namespace RefutingSat.Dense
open Complexity Finset Classical

variable {T : Type} [Fintype T] {P : T → Prop} {t u : T} {M ι : ℕ}

/-- How many elements before `t` have the property. -/
def position (P : T → Prop) (t : T) : ℕ := #{u | P u ∧ (Fintype.equivFin T u).val < Fintype.equivFin T t}

/-- The element that has the property and the number `ι`, if there is one. -/
def pick (P : T → Prop) (ι : ℕ) : Option T := if h : ∃ t, P t ∧ position P t = ι then some h.choose else none

def draw (M : ℕ) [NeZero M] (P : T → Prop) : Law (Option T) := law fun ι : Fin M => pick P ι

theorem position_lt_position (hu : P u) (lt : (Fintype.equivFin T u).val < Fintype.equivFin T t) :
    position P u < position P t := by
  refine card_lt_card ((ssubset_iff_of_subset fun w hw => ?_).2 ⟨u, mem_filter.2 ⟨mem_univ _, hu, lt⟩, by simp⟩)
  rw [mem_filter] at hw ⊢
  exact ⟨hw.1, hw.2.1, hw.2.2.trans lt⟩

theorem pick_eq_some : pick P ι = some t ↔ P t ∧ position P t = ι := by
  unfold pick
  split_ifs with h
  · refine ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun ht => congrArg _ ((Fintype.equivFin T).injective ?_)⟩
    have := position_lt_position (t := t) h.choose_spec.1
    have := position_lt_position (t := h.choose) ht.1
    have := h.choose_spec.2
    exact Fin.ext (by omega)
  · exact ⟨nofun, fun ht => absurd ⟨t, ht⟩ h⟩

/-- Each element with the property is drawn with probability `1 / M`. -/
theorem ex_draw [NeZero M] (few : ∑ t, indicator (P t) ≤ M) (φ : Option T → ℝ) :
    (draw M P).ex φ = φ none + (∑ t, indicator (P t) * (φ (some t) - φ none)) / M := by
  have expand (o : Option T) : φ o = φ none + ∑ t, indicator (o = some t) * (φ (some t) - φ none) := by
    cases o <;> simp [indicator_eq]
  have each (t) : (draw M P).pr (· = some t) = indicator (P t) / M := by
    simp only [draw, pr_law, pick_eq_some]
    by_cases ht : P t
    · have below : position P t < #{u | P u} := card_lt_card <|
        (ssubset_iff_of_subset fun w hw => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2.1⟩).2 ⟨t, by simpa, by simp⟩
      simp only [indicator, sum_boole, Nat.cast_le] at few
      simpa [ht, Fin.ext_iff, eq_comm (a := position P t)] using pr_unif_eq (⟨_, below.trans_le few⟩ : Fin M)
    · simp [ht]
  rw [Law.ex_congr _ expand]
  simp only [Law.ex_add, Law.ex_const, Law.ex_sum, Law.ex_mul_const, ex_indicator, each, sum_div, div_mul_eq_mul_div]

theorem sampled_draw {X : Type} [Bits X] [NeZero M] {N d : ℕ} {P : X → T → Prop} (small : Fintype.card T ≤ N)
    (easy : ∀ t, Easy N d (P · t)) : Sampled (Easy N (d + 7)) fun x => draw M (P x) := by
  refine .of_coins (unif (Fin M)) (g := fun ι x => pick (P x) ι) fun ι =>
    ⟨⟨univ, le_budget (by simp; omega), fun _ => mem_univ _⟩, fun Q => ?_⟩
  have chosen (t) : Easy N (d + 4) fun x => pick (P x) ι = some t := by
    have before : Easy N (d + 3) fun x => position (P x) t := Easy.card small fun u _ => (easy u).map (· ∧ _)
    exact ((easy t).mono.map₂ before fun p r => p ∧ r = ι).of_iff fun x => pick_eq_some
  have differs := Easy.exists small fun t => (chosen t).map (· ∧ ¬(Q (some t) ↔ Q none))
  refine (differs.decide fun p => Q none ↔ ¬p).congr fun x => congrArg _ (propext ?_)
  cases pick (P x) ι <;> by_cases h : Q none <;> simp [h]

end RefutingSat.Dense
