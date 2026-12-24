import SecretSBoxes.Mac.Equations
import SecretSBoxes.Requirements
import SecretSBoxes.Statements

/-!
# Cutting the chain (Section 2.2, Lemma 8.6)

A computation that reads its input once, and keeps only a narrow state, is a short sum of products. Cut it into segments
and sum over the states at the cuts. For fixed states, the bit "this segment leads from this state to that one" is a lookup
at the segment's own piece of the input, and only the true states make all these bits 1.
-/

noncomputable section
namespace SecretSBoxes
open Complexity Finset

/-- **A narrow state makes products.** The computation starts in a fixed state, and each further state is determined by the
previous one and the next piece of the input. -/
theorem sum_over_states {X P σ : Type} [Nonempty X] [Fintype σ] (state : ℕ → X → σ) (piece : ℕ → X → P)
    (start : ∀ x x', state 0 x = state 0 x')
    (narrow : ∀ a, (state (a + 1)).FactorsThrough fun x => (state a x, piece a x))
    (k : ℕ) (output : σ → F2) : ∃ T : (Fin k → σ) → Fin (k + 1) → P → F2,
      ∀ x, output (state (k + 1) x) = ∑ cuts, ∏ a, T cuts a (piece a x) := by
  classical
  obtain ⟨step, steps⟩ : ∃ step : ℕ → σ → P → σ, ∀ a x, state (a + 1) x = step a (state a x) (piece a x) := by
    have : Nonempty σ := .map (state 0) ‹_›
    choose step steps using fun a => (Function.factorsThrough_iff _).1 (narrow a)
    exact ⟨fun a => (step a).curry, fun a => congrFun (steps a)⟩
  induction k generalizing output with
  | zero =>
    refine ⟨fun _ _ p => output (step 0 (state 0 (Classical.arbitrary X)) p), fun x => ?_⟩
    simp [steps, start x (Classical.arbitrary X)]
  | succ k shorter =>
    -- The earlier segments tell whether the state at the last cut is `s`.
    choose T reaches using fun s => shorter fun s' => if s' = s then 1 else 0
    refine ⟨fun cuts => Fin.snoc (T (cuts 0) (Fin.tail cuts)) fun p => output (step (k + 1) (cuts 0) p), fun x => ?_⟩
    calc _ = ∑ s, (if state (k + 1) x = s then 1 else 0) * output (step (k + 1) s (piece (k + 1) x)) := by
          simp [steps (k + 1)]
      _ = _ := by
          rw [← (Fin.consEquiv fun _ => σ).sum_comp, Fintype.sum_prod_type]
          refine sum_congr rfl fun s _ => ?_
          rw [reaches, sum_mul]
          refine sum_congr rfl fun cuts _ => ?_
          rw [Fin.prod_univ_castSucc (n := k + 1)]
          simp [Fin.consEquiv]

namespace Mac
variable {r w : ℕ}

/-- The state of the MAC after `m` words of the message, or after all of them if there are fewer. -/
def stateAfter (S : Table w) (x : Message r w) : ℕ → Word w
  | 0 => 0
  | m + 1 => if h : m < r then S (stateAfter S x m + x ⟨m, h⟩) else stateAfter S x m

theorem stateAfter_eq_tag (S : Table w) (x : Message r w) {m : ℕ} (all : r ≤ m) : stateAfter S x m = tag S x := by
  have initial (m : ℕ) (h : m ≤ r) : stateAfter S x m = chain S 0 fun i => x (Fin.castLE h i) := by
    induction m with
    | zero => exact (chain_nil _ _ _).symm
    | succ m ih => rw [stateAfter, dite_eq_left (Nat.lt_of_succ_le h), ih (by omega), chain_last]; rfl
  induction m, all using Nat.le_induction with
  | base => exact initial r le_rfl
  | succ m all ih => rwa [stateAfter, dite_eq_right (by omega)]

/-- Only one word passes from a segment to the next. -/
theorem stateAfter_segment (S : Table w) {l a : ℕ} {x x' : Message r w}
    (state : stateAfter S x (a * l) = stateAfter S x' (a * l)) (words : segment l a x = segment l a x') :
    ∀ i ≤ l, stateAfter S x (a * l + i) = stateAfter S x' (a * l + i)
  | 0, _ => state
  | i + 1, within => by
    have word := congrFun words ⟨i, within⟩
    rw [← add_assoc, stateAfter, stateAfter, stateAfter_segment S state words i (by omega)]
    split_ifs with h
    · simp only [segment, dite_eq_left h] at word
      rw [word]
    · rfl

theorem _root_.SecretSBoxes.tag_is_a_sum_of_products : TagIsASumOfProducts := by
  intro r w k l S j covers
  simpa only [stateAfter_eq_tag _ _ covers] using
    sum_over_states (fun a (x : Message r w) => stateAfter S x (a * l)) (segment l) (by simp [stateAfter])
      (fun a x x' same => by
        obtain ⟨state, words⟩ := Prod.mk.inj same
        simpa only [Nat.succ_mul] using stateAfter_segment S state words l le_rfl) k (· j)

/-- The piece number `a` of a point: its first word, and a segment of the rest. -/
def piece {n : ℕ} (k : ℕ) (a : Fin (k + 1)) (p : Point n w) : Fin (k + 1) → Word w := Fin.cons p.1 (segment k a p.2)

theorem piece_isProj {n : ℕ} (k : ℕ) (a : Fin (k + 1)) : IsProj (piece (n := n) (w := w) k a) :=
  .cons IsProj.id.fst <| .pi fun i => by
    by_cases h : a * k + i < n + 1 <;> simp only [segment, h, dite_true, dite_false] <;> fun_prop

/-- **Lemma 8.6.** With about `√r` segments, both the number of products and the length of a table are about `N ^ √r`. The
lone lookup is one more product. -/
theorem secondWord_isSumOfProducts {n k : ℕ} (large : 1 ≤ w) (covers : n + 1 ≤ (k + 1) * k) (S : SBox w) (j : Fin w) :
    IsSumOfProducts (piece k) (N w ^ (k + 1)) fun p : Point n w => secondWord S p j := by
  obtain ⟨T, chain⟩ := tag_is_a_sum_of_products (n + 1) w k k S.symm j covers
  refine ⟨Option (Fin k → Word w), inferInstance, fun i a y => i.elim (S (y 0) j) fun cuts => T cuts a (Fin.tail y), ?_,
    fun p => ?_⟩
  · rw [Fintype.card_option, Fintype.card_fun, card_word, Fintype.card_fin]
    exact Nat.pow_lt_pow_right (Nat.pow_le_pow_right two_pos large) k.lt_succ_self
  · have idempotent (b : F2) : b ^ (k + 1) = b := IsIdempotentElem.pow_succ_eq k (F2.mul_self b)
    simp [secondWord, piece, Fintype.sum_option, chain, idempotent]

end Mac
end SecretSBoxes
