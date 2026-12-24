import Superlinear.Routing.Delivery
import Superlinear.Routing.Sparse

/-! # Routing in three hops (Lemma 17.7, Step 3)

After the hops, a few words of the batch are still undelivered: the exceptional ones, and those that overflowed. If the
labels are a permutation, just as few positions are empty. So sparse send-receive can finish the job. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
set_option synthInstance.maxSize 4096
variable {O : Oracle} {U A J Γ Ξ Υ ω : Type} [Fintype U] [Fintype A] [DecidableEq A] [Fintype J]
  {N n κ w v t c : ℕ} {ε : ℝ}

/-- The number of empty positions. -/
def numEmpty {ι : Type} [Fintype ι] (received : ι → Word v) : ℕ := (univ.filter fun p => received p = bin v 0).card

/-- If the labels are a permutation and no word is 0, then a letter is waiting for each empty position. -/
theorem PartialDelivery.numEmpty_le {label : A → A} {word received : A → Word v} {left : J → Letter A v}
    (h : PartialDelivery label word received left) (distinct : Function.Injective label)
    (nonzero : ∀ i, word i ≠ bin v 0) : numEmpty received ≤ numItems left := by
  rw [numItems_eq_card]
  refine le_trans (card_le_card fun p empty => ?_) (card_image_le (f := fun j => (left j).2.1))
  obtain ⟨i, rfl⟩ := distinct.bijective_of_finite.2 p
  obtain ⟨-, waiting⟩ := (h.complete distinct i).resolve_left fun same => nonzero i (same ▸ (mem_filter.1 empty).2)
  obtain ⟨j, present, destination⟩ :=
    exists_of_inbox_ne_zero (waiting.trans_ne fun zero => nonzero i (by rw [← zero, Complexity.bin_num]))
  exact mem_image.2 ⟨j, by simpa using present, destination⟩

/-! ## Completing the deliveries of a batch -/

section
variable (t) (received : U → A → Word v) (left : U → J → Letter A v)

/-- The empty positions ask for their inboxes. If more than `t` are empty in the whole batch, the labels cannot be a
permutation, and nobody asks. -/
def completed (p : U × A) : Word v :=
  if received p.1 p.2 = bin v 0 then
    if (numEmpty fun p : U × A => received p.1 p.2) ≤ t then bin v (inbox (left p.1) p.2) else bin v 0
  else received p.1 p.2

omit [DecidableEq A] in
theorem numEmpty_batch : (numEmpty fun p : U × A => received p.1 p.2) = ∑ u, numEmpty (received u) := by
  simp only [numEmpty, card_filter, Fintype.sum_prod_type]

variable {t received left}

/-- If at most `t` letters of the batch were left, all words have now arrived. -/
theorem fullDelivery_completed {label : U × A → A} {word : U × A → Word v}
    (delivery : ∀ u, PartialDelivery (fun i => label (u, i)) (fun i => word (u, i)) (received u) (left u))
    (nonzero : ∀ i, word i ≠ bin v 0) (few : ∑ u, numItems (left u) ≤ t) :
    FullDelivery (fun i => (i.1, label i)) word (completed t received left) where
  sound := fun (u, p) filled => by
    obtain ⟨i, named⟩ := (delivery u).sound p <| not_and_or.1 fun ⟨empty, noMail⟩ =>
      filled (by simp [completed, empty, noMail])
    exact ⟨(u, i), Prod.ext rfl named⟩
  complete := fun injective (u, i) => by
    have distinct (u : U) : Function.Injective fun i => label (u, i) :=
      fun i j same => congrArg Prod.snd (injective (a₁ := (u, i)) (a₂ := (u, j)) (Prod.ext rfl same))
    have fewEmpty : (numEmpty fun p : U × A => received p.1 p.2) ≤ t := by
      rw [numEmpty_batch]
      exact (sum_le_sum fun u _ => (delivery u).numEmpty_le (distinct u) fun _ => nonzero _).trans few
    rcases (delivery u).complete (distinct u) i with arrived | ⟨empty, waiting⟩
    · simp [completed, arrived, nonzero]
    · simp [completed, empty, fewEmpty, waiting]

end

/-- **Step 3** is one sparse send-receive, with at most `t` senders and `t` receivers. -/
theorem computes_completed [Strings A] [Nonempty U] (sparse : SendsSparsely O U (len A) (2 * t) v c)
    (senders : Fintype.card J ≤ 4 * Fintype.card A) (pos : 0 < v) :
    ComputesOn O 1 (fun z : (U → A → Word v) × (U → J → Letter A v) => ∑ u, numItems (z.2 u) ≤ t)
      (fun (received, left) => completed t received left) (c + 30 * (Fintype.card (U × A) * v)) := by
  have count : HasCirc (fun y : U × A → Word v => bin (Fintype.card (U × A)) (numEmpty y))
    (5 * Fintype.card (U × A) + Fintype.card (U × A) * (2 * v)) := by unfold numEmpty; gates
  have test := Circ.at_most _ t count fun _ => (card_le_univ _).trans_lt Nat.lt_two_pow_self
  have mailed := (sparse J A rfl (card_strings A ▸ senders)).on
    (fun z : (U → A → Word v) × (U → J → Letter A v) => ∑ u, numItems (z.2 u) ≤ t)
    (fun (received, left) =>
      let few := decide ((numEmpty fun p : U × A => received p.1 p.2) ≤ t)
      fun u => (left u, fun p => decide (few ∧ received u p = bin v 0)))
    fun (received, left) fewLeft => by
      simp only [numItems_eq_card] at fewLeft
      simp only [traffic, sum_add_distrib, Nat.two_mul]
      refine Nat.add_le_add fewLeft ?_
      by_cases few : (numEmpty fun p : U × A => received p.1 p.2) ≤ t
      · simp only [few, decide_true, true_and, decide_eq_true_eq]
        exact (numEmpty_batch received).symm.trans_le few
      · simp [few]
  have program := mailed.map fun ((received, _), answer) (p : U × A) =>
    if received p.1 p.2 = bin v 0 then answer p.1 p.2 else received p.1 p.2
  refine program.finish (fun z _ => funext fun p => ?value) ?cost
  case value => exact ite_congr rfl (fun empty => by simp [mail, empty]) fun _ => rfl
  case cost =>
    lengths
    linarith [Nat.le_mul_of_pos_right (Fintype.card U * Fintype.card A) pos,
      Nat.mul_pos (Fintype.card_pos (α := U)) (Fintype.card_pos (α := A))]

/-! ## The whole routing -/

/-- The array `u` of a batch, with its words in envelopes. -/
def sealedArray [Strings ω] (v : ℕ) : RoutingInput (U × A) Ξ A ω → (u : U) → RoutingInput A Ξ A (Word v)
  | (exceptional, direction, label, word), u =>
    (fun i => exceptional (u, i), fun i => direction (u, i), fun i => label (u, i), fun i => envelope v (word (u, i)))

variable [AddCommGroup Γ] [Fintype Γ]

/-- **The paper's promise.** At most `t` items of the batch are exceptional, and every other item has its label one step
away, in its direction. -/
def RoutingPromise (step : Ξ → Γ) (t : ℕ) : RoutingInput (U × Γ × Word n) Ξ (Γ × Word n) ω → Prop
  | (exceptional, direction, label, _) =>
    (univ.filter fun i => exceptional i).card ≤ t ∧ ∀ i, ¬exceptional i → (label i).1 = i.2.1 + step (direction i)

variable [Nonempty U] [AddCommGroup Ξ] [Strings Γ] [Strings Ξ] [Strings Υ] [Strings ω] [LinearBits Ξ] [Fintype Ξ]
  [Fintype Υ] [DecidableEq Γ] [DecidableEq Ξ] [DecidableEq Υ]

/-- **Lemma 17.7: routing in three hops.** Under the promise, a constant number of passes and one sparse send-receive
permute every array of the batch `U` by its labels, and reject labels that are not a permutation.

The cells have `2 ^ n` positions, a number that the paper calls n. So the hypothesis `few` is the logarithm of its
|Ξ|²|Υ| ≤ n. The hypothesis `overflow` is its ε|Ξ|m ≤ t, summed over the batch. -/
theorem routing_in_three_hops (M : Multiprefix O N (n + 2) κ w) (D : Directions Γ Ξ Υ ε)
    (sparse : SendsSparsely O U (len (Γ × Word n)) (2 * (2 * t)) v c) (batch : N ∣ Fintype.card U)
    (few : 2 * len Ξ + len Υ ≤ n) (overflow : ε * Fintype.card Ξ * Fintype.card (U × Γ × Word n) ≤ t) (wide : w ≤ v)
    (addresses : len Γ ≤ v) (fits : len ω < v) :
    ∃ F : RoutingInput (U × Γ × Word n) Ξ (Γ × Word n) ω → (U × Γ × Word n → ω) → ℝ,
      Runs O 1 F (c + 4000 * (κ * Fintype.card (U × Γ × Word n) * v)) ∧
      ∀ exceptional direction label X, RoutingPromise D.step t (exceptional, direction, label, X) →
        ∀ Y, F (exceptional, direction, label, X) Y = moves (fun i => (i.1, label i)) X Y := by
  obtain ⟨route, routing, delivers⟩ := exists_partial_routing M D few wide addresses
  -- The hops leave at most `t` overflowing and `t` exceptional items in all arrays together.
  have fewLeft (x : RoutingInput (U × Γ × Word n) Ξ (Γ × Word n) ω) (promise : RoutingPromise D.step t x) :
      ∑ u, numItems (route (sealedArray v x u)).2 ≤ 2 * t := by
    obtain ⟨exceptional, direction, label, X⟩ := x
    have exceptions : ∑ u, (univ.filter fun i => exceptional (u, i)).card ≤ t := by
      simpa only [card_filter, Fintype.sum_prod_type] using promise.1
    rw [← Nat.cast_le (α := ℝ), Nat.cast_sum] at exceptions ⊢
    refine (sum_le_sum fun u _ => (delivers _ _ _ _ fun i => promise.2 (u, i)).2).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    lengths at overflow ⊢
    push_cast at overflow ⊢
    linarith only [overflow, exceptions]
  have hops := (routing.batch (N' := 1) U (by simpa using batch)).on (s := 0) (RoutingPromise (ω := ω) D.step t)
    (sealedArray v) (fun _ promise u i => promise.2 (u, i)) (by unfold sealedArray; gates)
  have lastStep := computes_completed (J := Γ × Word (n + 1) ⊕ Γ × Word n) sparse
    (by lengths; rw [Nat.pow_succ, ← Nat.mul_assoc]; omega) (by omega)
  have program := hops.call lastStep (fun (_, result) => (fun u => (result u).1, fun u => (result u).2)) fewLeft
  -- Accept if every position is now filled.
  obtain ⟨F, runs, value⟩ := program.moves_of_delivery (fun (_, _, label, _) i => (i.1, label i))
    (fun (_, _, _, X) => X) fits fun x promise =>
      fullDelivery_completed (fun u => (delivers _ _ _ _ fun i => promise.2 (u, i)).1)
        (fun _ => envelope_ne_zero fits _) (fewLeft x promise)
  refine ⟨F, runs.le ?_, fun _ _ _ _ => value _⟩
  have unit := (M.units wide (Fintype.card (U × Γ × Word n))).1
  lengths at unit ⊢
  linarith [Nat.zero_le (Fintype.card U * (Fintype.card Γ * 2 ^ n) * v)]

end Superlinear.Recursion
