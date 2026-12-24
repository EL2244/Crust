import Shared.Probability.Basic
import Shared.Probability.Entropy.Families

/-!
# Small sets have little entropy

Pinning needs a bound on the entropy of a private list, and on that of the whole history of a set that grows with time.
Both come from writing the set down.
-/

noncomputable section
namespace Garbling.Blind
open Classical Real

variable {Ω α : Type}

/-- A set of at most `z` elements, each of which has a name of `b` bits, has at most `z * b` bits of entropy. -/
theorem entropy_small_set (μ : Law Ω) (A : Ω → Finset α) (U : Finset α) {z b : ℕ} (hU : U.card < 2 ^ b)
    (h : ∀ ω ∈ μ.support, A ω ⊆ U ∧ (A ω).card ≤ z) : (μ.map A).entropy ≤ z * b := by
  have code : (μ.map A).entropy ≤ (μ.map fun ω (i : Fin z) => (A ω).toList[i.val]?).entropy := by
    have key : ∀ ω ∈ μ.support, ∀ a, a ∈ A ω ↔ ∃ i : Fin z, (A ω).toList[i.val]? = some a := fun ω hω a => by
      rw [← Finset.mem_toList, List.mem_iff_getElem?]
      refine ⟨fun ⟨i, hi⟩ => ⟨⟨i, ?_⟩, hi⟩, fun ⟨i, hi⟩ => ⟨i, hi⟩⟩
      have := (List.getElem?_eq_some_iff.1 hi).1
      rw [Finset.length_toList] at this
      exact this.trans_le (h ω hω).2
    refine μ.entropy_map_mono _ _ fun ω hω ω' hω' e => Finset.ext fun a => ?_
    rw [key ω hω, key ω' hω']
    exact exists_congr fun i => by rw [show (A ω).toList[i.val]? = _ from congrFun e i]
  refine code.trans ((Law.entropy_family_le_sum μ fun (i : Fin z) ω => (A ω).toList[i.val]?).trans ?_)
  refine (Finset.sum_le_sum (g := fun _ => (b : ℝ)) fun i _ => ?_).trans (by simp)
  refine (Law.entropy_le_logb_card_of_subset _ (s := U.insertNone) fun o ho => ?_).trans ?_
  · obtain ⟨ω, hω, rfl⟩ := Law.mem_support_map.1 ho
    exact Finset.mem_insertNone.2 fun a e => (h ω hω).1 (Finset.mem_toList.1 (List.mem_of_getElem? e))
  · rw [Finset.card_insertNone, logb_le_iff_le_rpow one_lt_two (by positivity), rpow_natCast]
    exact_mod_cast hU

/-- The history of a set that grows and stays small is determined by the time at which each element enters it. -/
theorem entropy_growing_set (μ : Law Ω) (A : Ω → ℕ → α → Prop) (U : Finset α) {T z b : ℕ} (hU : U.card * T < 2 ^ b)
    (grows : ∀ ω, Monotone (A ω)) (small : ∀ ω ∈ μ.support, ∃ B ⊆ U, B.card ≤ z ∧ ∀ s < T, ∀ a, A ω s a → a ∈ B) :
    (μ.map fun ω (s : Fin T) => A ω s).entropy ≤ z * b := by
  let enter (ω : Ω) := (U ×ˢ Finset.range T).filter fun w => IsLeast {s | A ω s w.1} w.2
  have key : ∀ ω ∈ μ.support, ∀ t < T, ∀ a, A ω t a ↔ ∃ s ≤ t, (a, s) ∈ enter ω := fun ω hω t ht a => by
    obtain ⟨B, sub, -, hB⟩ := small ω hω
    refine ⟨fun ha => ?_, fun ⟨s, le, hs⟩ => grows ω le a (Finset.mem_filter.1 hs).2.1⟩
    have least := Nat.isLeast_find (p := (A ω · a)) ⟨t, ha⟩
    exact ⟨_, least.2 ha, Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨sub (hB t ht a ha), Finset.mem_range.2 ((least.2 ha).trans_lt ht)⟩, least⟩⟩
  refine (μ.entropy_map_mono _ enter fun ω hω ω' hω' e => ?_).trans
    (entropy_small_set μ enter (U ×ˢ Finset.range T) (by simpa using hU) fun ω hω => ⟨Finset.filter_subset _ _, ?_⟩)
  · funext s a
    rw [key ω hω s s.2, key ω' hω' s s.2, e]
  · obtain ⟨B, -, card, hB⟩ := small ω hω
    refine (Finset.card_le_card_of_injOn Prod.fst (fun w hw => ?_) fun w hw w' hw' e => ?_).trans card
    · have := Finset.mem_filter.1 hw
      exact hB _ (Finset.mem_range.1 (Finset.mem_product.1 this.1).2) _ this.2.1
    · exact Prod.ext e ((Finset.mem_filter.1 hw).2.unique (e ▸ (Finset.mem_filter.1 hw').2))

/-- The same for a growing set that counts as everything once it has more than `cap` elements. The time at which this
happens is one more thing to write down. -/
theorem entropy_capped_set (μ : Law Ω) (F : ℕ → Ω → Finset α) {U : Finset α} {T b : ℕ} (cap : ℕ)
    (bits : (U.card + 1) * T < 2 ^ b) (grows : Monotone F) (within : ∀ ω ∈ μ.support, ∀ s, F s ω ⊆ U) :
    (μ.map fun ω (s : Fin T) a => cap < (F s ω).card ∨ a ∈ F s ω).entropy ≤ (cap + 1) * b := by
  rw [Nat.add_mul] at bits
  let early (ω : Ω) (s : ℕ) (a : α) := ∃ s' ≤ s, (F s' ω).card ≤ cap ∧ a ∈ F s' ω
  let full (ω : Ω) (s : ℕ) (_ : Unit) := cap < (F s ω).card
  have few (T : ℕ) (ω) (hω : ω ∈ μ.support) : ∃ B ⊆ U, B.card ≤ cap ∧ ∀ s < T, ∀ a, early ω s a → a ∈ B := by
    induction T with
    | zero => exact ⟨∅, by simp⟩
    | succ T ih =>
      by_cases fits : (F T ω).card ≤ cap
      · exact ⟨_, within ω hω T, fits, fun s lt a ⟨s', le, _, h⟩ => grows (by omega) ω h⟩
      · obtain ⟨B, sub, card, all⟩ := ih
        refine ⟨B, sub, card, fun s lt a ⟨s', le, h⟩ => all s' ?_ a ⟨s', le_rfl, h⟩⟩
        have : s' ≠ T := fun e => fits (e ▸ h.1)
        omega
  have sets := entropy_growing_set μ early U (T := T) (b := b) (by omega)
    (fun _ _ _ le _ => Exists.imp fun _ h => ⟨h.1.trans le, h.2⟩) (few T)
  have overflow := entropy_growing_set μ full {()} (T := T) (z := 1) (b := b) (by rw [Finset.card_singleton]; omega)
    (fun ω _ _ le _ h => h.trans_le (Finset.card_le_card (grows le ω))) fun _ _ => ⟨{()}, by simp⟩
  have key (ω : Ω) (s : ℕ) (a : α) : cap < (F s ω).card ∨ a ∈ F s ω ↔ full ω s () ∨ early ω s a := by
    rcases lt_or_ge cap (F s ω).card with h | h
    · exact iff_of_true (.inl h) (.inl h)
    · exact or_congr_right ⟨fun mem => ⟨s, le_rfl, h, mem⟩, fun ⟨_, le, _, mem⟩ => grows le ω mem⟩
  refine (μ.entropy_map_mono _ (fun ω => (fun s : Fin T => early ω s, fun s : Fin T => full ω s))
    fun ω _ ω' _ e => ?_).trans ((μ.entropy_pair_le _ _).trans (by push_cast at overflow; linarith))
  funext s a
  rw [key, key]
  exact congrArg (fun y => y.2 s () ∨ y.1 s a) e

end Garbling.Blind
