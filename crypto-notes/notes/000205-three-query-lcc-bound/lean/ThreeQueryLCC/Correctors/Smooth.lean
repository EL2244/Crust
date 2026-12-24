import ThreeQueryLCC.Definitions
import Shared.Cryptography.Ideal.Basic
import Shared.Probability.Events

/-!
# Smooth correctors (Section 8.1)

A corrector is smooth if no position is likely to occur in its decision tree. Every corrector can be made smooth: the
likely positions are so few that we may pretend that an adversary has overwritten them all with one symbol. From then on
we only ever run the corrector on uncorrupted codewords.
-/

noncomputable section

namespace ThreeQueryLCC.Correctors

open Cryptography (QueryAlg)
open Finset hiding card
open Fintype (card)

variable {ι A : Type} [DecidableEq ι] [Fintype A] {q : ℕ} {ρ δ ε : ℝ} {C : Set (ι → A)}

/-- The positions that occur in a tree, whether or not a given word leads to them. -/
def nodes : QueryAlg ι A A → Finset ι
  | .ret _ => ∅
  | .ask p next => insert p (univ.biUnion fun a => nodes (next a))

theorem run_congr {x y : ι → A} {T : QueryAlg ι A A} (h : ∀ p ∈ nodes T, x p = y p) : T.run x = T.run y := by
  induction T with
  | ret a => rfl
  | ask p next ih =>
    rw [QueryAlg.run, QueryAlg.run, h p (mem_insert_self _ _)]
    exact ih _ fun p' hp' => h p' (mem_insert_of_mem (mem_biUnion.2 ⟨_, mem_univ _, hp'⟩))

/-- A tree of depth `q` has fewer than `2 |A| ^ (q - 1)` nodes. -/
theorem card_nodes_le [Nontrivial A] {T : QueryAlg ι A A} (h : T.AtMost q) :
    card A * #(nodes T) + 2 ≤ 2 * card A ^ q := by
  have two : 2 ≤ card A := Fintype.one_lt_card
  induction T generalizing q with
  | ret a => simpa [nodes] using Nat.one_le_pow q (card A) (by omega)
  | ask p next ih =>
    obtain _ | q := q
    · exact h.elim
    have root : #(nodes (.ask p next)) ≤ ∑ a, #(nodes (next a)) + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_biUnion_le 1)
    calc card A * #(nodes (.ask p next)) + 2 ≤ card A * (∑ a, #(nodes (next a)) + 1) + card A := by gcongr
      _ = ∑ a, (card A * #(nodes (next a)) + 2) := by simp [sum_add_distrib, ← mul_sum]; ring
      _ ≤ ∑ _a : A, 2 * card A ^ q := sum_le_sum fun a _ => ih a (h a)
      _ = 2 * card A ^ (q + 1) := by simp; ring

/-- A tree can answer its queries to the set `S` by a fixed symbol instead of asking them. -/
theorem exists_pruned (S : Finset ι) (a₀ : A) (T : QueryAlg ι A A) : ∃ T' : QueryAlg ι A A,
    (∀ q, T.AtMost q → T'.AtMost q) ∧ (∀ p ∈ nodes T', p ∈ nodes T ∧ p ∉ S) ∧
      ∀ x, T'.run x = T.run fun p => if p ∈ S then a₀ else x p := by
  induction T with
  | ret a => exact ⟨.ret a, by simp [nodes]⟩
  | ask p next ih =>
    choose next' depth sub run using ih
    by_cases hp : p ∈ S
    · refine ⟨next' a₀, ?_, ?_, by simp [hp, run]⟩
      · rintro (_ | q) h
        exacts [h.elim, (depth a₀ q (h a₀)).mono q.le_succ]
      · simp only [nodes, mem_insert, mem_biUnion, mem_univ, true_and]
        exact fun p' hp' => ⟨.inr ⟨a₀, (sub _ _ hp').1⟩, (sub _ _ hp').2⟩
    · refine ⟨.ask p next', ?_, ?_, by simp [hp, run]⟩
      · rintro (_ | q) h
        exacts [h.elim, fun a => depth a q (h a)]
      · simp only [nodes, mem_insert, mem_biUnion, mem_univ, true_and]
        rintro p' (rfl | ⟨a, hp'⟩)
        exacts [⟨.inl rfl, hp⟩, ⟨.inr ⟨a, (sub _ _ hp').1⟩, (sub _ _ hp').2⟩]

variable [Fintype ι]

/-- **Definition 8.1.** The code has a `q`-query corrector that is `δ`-smooth with error `ε`. -/
def IsSmooth (q : ℕ) (δ ε : ℝ) (C : Set (ι → A)) : Prop :=
  ∀ i, ∃ corrector : Law (QueryAlg ι A A), (∀ T ∈ corrector.support, T.AtMost q) ∧
    (∀ p, (corrector.pr fun T => p ∈ nodes T) ≤ 1 / (δ * card ι)) ∧
    ∀ x ∈ C, 1 - ε ≤ corrector.pr fun T => T.run x = x i

variable [DecidableEq A]

/-- **Lemma 8.2.** Every corrector can be made smooth. -/
theorem isSmooth_of_isLCC [Nontrivial A] (h : IsLCC q ρ ε C) (hρ : 0 < ρ) :
    IsSmooth q (ρ * card A / (2 * card A ^ q)) ε C := by
  intro i
  obtain ⟨μ, depth, correct⟩ := h i
  have hn : (0 : ℝ) < card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  have hA : (0 : ℝ) < card A := Nat.cast_pos.2 Fintype.card_pos
  set threshold : ℝ := 1 / (ρ * card A / (2 * card A ^ q) * card ι) with ht
  let likely := univ.filter fun p => threshold < μ.pr fun T => p ∈ nodes T
  have few : #likely ≤ ρ * card ι := by
    refine le_of_mul_le_mul_right ?_ (show 0 < threshold by positivity)
    calc #likely * threshold = ∑ _p ∈ likely, threshold := by simp
      _ ≤ ∑ p ∈ likely, μ.pr fun T => p ∈ nodes T := sum_le_sum fun p hp => (mem_filter.1 hp).2.le
      _ ≤ 2 * card A ^ q / card A := by
        rw [← μ.ex_card_filter]
        refine μ.ex_le_const_support fun T hT => (le_div_iff₀' hA).2 ?_
        have sub : #(likely.filter (· ∈ nodes T)) ≤ #(nodes T) := card_le_card fun p hp => (mem_filter.1 hp).2
        exact_mod_cast (Nat.mul_le_mul_left _ sub).trans (Nat.le_of_add_right_le (card_nodes_le (depth T hT)))
      _ = ρ * card ι * threshold := by rw [ht]; field_simp
  choose prune depth' sub run using exists_pruned likely (Classical.arbitrary A)
  refine ⟨μ.map prune, fun T' hT' => ?_, fun p => ?_, fun x hx => ?_⟩
  · obtain ⟨T, hT, rfl⟩ := Law.mem_support_map.1 hT'
    exact depth' T q (depth T hT)
  · rw [Law.pr_map]
    by_cases hp : p ∈ likely
    · rw [μ.pr_eq_zero fun T hT => (sub T p hT).2 hp]
      positivity
    · exact (μ.pr_mono fun T hT => (sub T p hT).1).trans (by simpa [likely] using hp)
  · simp only [Law.pr_map, run]
    refine correct x hx _ (le_trans (Nat.cast_le.2 (card_le_card fun p hp => ?_)) few)
    by_contra out
    simp [out] at hp

/-- Codewords are far apart: where two of them differ, the corrector usually tells them apart, and to do so it must
read another position at which they differ. -/
theorem IsSmooth.distance (h : IsSmooth q δ ε C) (hδ : 0 < δ) (hε : ε ≤ 1 / 4) :
    Code.DistanceAtLeast C (δ / 2 * card ι) := by
  intro x hx y hy ne
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  obtain ⟨μ, -, smooth, correct⟩ := h i
  have hn : (0 : ℝ) < card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  have key : 1 / 2 ≤ hammingDist x y * (1 / (δ * card ι)) :=
    calc 1 / 2 ≤ μ.pr fun T => T.run x = x i ∧ T.run y = y i :=
          le_trans (by linarith [correct x hx, correct y hy]) (μ.le_pr_and _ _)
      _ ≤ μ.pr fun T => ∃ p ∈ univ.filter fun p => x p ≠ y p, p ∈ nodes T := μ.pr_mono fun T hT => by
          by_contra none
          refine hi (hT.1 ▸ hT.2 ▸ run_congr fun p hp => ?_)
          by_contra differ
          exact none ⟨p, by simpa using differ, hp⟩
      _ ≤ _ := μ.pr_exists_mem_le_card_mul _ fun p _ => smooth p
  rw [mul_one_div, le_div_iff₀ (by positivity)] at key
  linarith

end ThreeQueryLCC.Correctors
