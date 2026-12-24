import Superlinear.Routing.LightArrays

/-! # Sparse send-receive for batches (Lemma 17.6)

In a batch of arrays we only know that the total traffic is small, and a single array may still have a lot. The *light*
arrays are served by Lemma 17.4. The *heavy* arrays are few, so a signed selection gathers them in their turn, and each
gets a full pass. The files in `Levels/` call this tool *sparse mail*. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
set_option synthInstance.maxSize 4096
variable {O : Oracle} {A J U R : Type} [Strings A] [Fintype A] [Fintype J] [Fintype U] [Fintype R]
  {N n t t' size c c' s k B κ w v : ℕ}

/-- Send-receive in each array of the batch `U` costs `c` in all, provided that the total traffic is at most `t`. An
array has `2 ^ B` positions and at most four times as many locations for letters, whose words have `v` bits. -/
def SendsSparsely (O : Oracle) (U : Type) [Fintype U] (B t v c : ℕ) : Prop :=
  ∀ (J A : Type) [Fintype J] [Strings A] [Fintype A] [DecidableEq A], len A = B → Fintype.card J ≤ 4 * 2 ^ B →
    ComputesOn O 1 (fun x : U → Post J A v => ∑ u, traffic (x u) ≤ t) (fun x u => mail (x u)) c

theorem SendsSparsely.le (h : SendsSparsely O U B t v c) (le : c ≤ c') : SendsSparsely O U B t v c' :=
  fun J A _ _ _ _ length senders => (h J A length senders).le le

/-- Markov's inequality: if the total load is at most `t' * t`, then at most `t'` arrays have a load above `t`. -/
theorem few_heavy_arrays {load : U → ℕ} (few : ∑ u, load u ≤ t' * t) :
    (univ.filter fun u => decide (¬load u ≤ t)).card ≤ t' := by
  refine Nat.le_of_mul_le_mul_right (le_trans ?_ (few.trans (Nat.mul_le_mul_left t' t.le_succ))) t.succ_pos
  rw [card_filter, sum_mul]
  exact sum_le_sum fun u _ => by simp only [decide_eq_true_eq]; split_ifs <;> omega

section
variable (senders : Fintype.card J ≤ 4 * Fintype.card A) (keys : len A + 3 ≤ v)
include senders keys

theorem len_post_le : len (Post J A v) ≤ 9 * (Fintype.card A * v) := by
  lengths
  linarith [Nat.mul_le_mul senders (show 1 + (len A + v) ≤ 2 * v by omega),
    Nat.mul_le_mul_left (Fintype.card A) (show 1 ≤ v by omega)]

/-- A linear number of gates tells whether an array is light. -/
theorem hasCirc_light (t : ℕ) : HasCirc (fun x : Post J A v => traffic x ≤ t) (40 * (Fintype.card A * v)) := by
  have pos := Fintype.card_pos (α := A)
  have count : HasCirc (fun x : Post J A v => bin (len A + 3) (traffic x)) (25 * Fintype.card A + 5 * v) := by
    unfold traffic
    gates
  refine (Circ.at_most _ t count fun x => ?_).mono ?_
  · rw [Nat.pow_add, ← card_strings]
    exact (Nat.add_le_add (card_le_univ _) (card_le_univ _)).trans_lt (by omega)
  · linarith [Nat.le_mul_of_pos_left v pos, Nat.mul_le_mul_left (Fintype.card A) (show 1 ≤ v by omega)]

variable [DecidableEq A]

/-- **Light and heavy arrays.** Given a program for the arrays with a traffic of at most `t`, and a program for any
array, we pay for the first in every array, but for the second only in the slots `R` into which `t'` heavy arrays can be
gathered. -/
theorem mail_in_batch [Nonempty U] [Nonempty R] (S : Selection U R t' size)
    (light : ComputesOn O N (fun x : Post J A v => traffic x ≤ t) mail c)
    (any : Computes O N (mail : Post J A v → A → Word v) c') (batchU : N ∣ Fintype.card U)
    (batchR : N ∣ Fintype.card R) :
    ComputesOn O 1 (fun x : U → Post J A v => ∑ u, traffic (x u) ≤ t' * t) (fun x u => mail (x u))
      (Fintype.card U * (c + 200 * (Fintype.card A * v)) + Fintype.card R * c' +
        size * (14 * (Fintype.card A * v) + O.guessPrice)) := by
  let Few (x : U → Post J A v) : Prop := ∑ u, traffic (x u) ≤ t' * t
  have isLight := hasCirc_light senders keys t
  -- For the first program, replace the heavy arrays by arrays without flags.
  have lightArrays := (light.batch (N' := 1) U (by simpa using batchU)).on Few
    (fun x u => if traffic (x u) ≤ t then x u else (fun _ => (false, blank _), fun _ => false))
    fun x _ u => by split_ifs with h; exacts [h, by simp [traffic]]
  -- For the second, each array is one item, and the heavy arrays are flagged.
  have atSlots := (any.batch (N' := 1) R (by simpa using batchR)).on (fun _ => True)
    fun x : Unit × (R → Post J A v) => x.2
  have heavyArrays := (S.pointwise (fun _ : Unit => mail) (fun _ => bin v 0) atSlots).on Few
    (fun x => ((), fun u => decide (¬traffic (x u) ≤ t), x)) fun _ few => few_heavy_arrays few
  have program := (lightArrays.pair heavyArrays).map fun (x, ifLight, ifHeavy) u =>
    if traffic (x u) ≤ t then ifLight u else ifHeavy u
  refine program.finish (fun x _ => funext fun u => ?value) ?cost
  case value => by_cases h : traffic (x u) ≤ t <;> simp [h, -not_le]
  case cost =>
    have post := len_post_le senders keys
    have pos : 1 ≤ Fintype.card A * v := Nat.mul_pos Fintype.card_pos (by omega)
    lengths at post ⊢
    linarith only [Nat.mul_le_mul_left size post, Nat.mul_le_mul_left size pos, Fintype.card_pos (α := U),
      Nat.mul_le_mul_left (Fintype.card U) post, Nat.mul_le_mul_left (Fintype.card U) pos]

end

/-- Send-receive in any array, by one pass over all of it. -/
theorem mail_by_full_pass [DecidableEq A] (M : Multiprefix O N (len A + 3) κ w)
    (senders : Fintype.card J ≤ 4 * Fintype.card A) (wide : w ≤ v) :
    Computes O N (mail : Post J A v → A → Word v) (100 * (κ * Fintype.card A * v)) := by
  have room : 2 ^ (len A + 3) = Fintype.card A * 8 := by rw [card_strings, Nat.pow_add]
  have inboxes := (M.deliver (ι := J) (ι' := A) (K := A) (wide := wide)).on (fun _ => True)
    fun ((letters, _) : Post J A v) => (letters, fun p => p)
  have program := inboxes.map fun ((_, asks), received) p => if asks p then received p else bin v 0
  refine program.le ?_
  lengths
  rw [room]
  linarith [M.units wide (Fintype.card A), Fintype.card_pos (α := A)]

/-- **Lemma 17.6.** Suppose that a pass costs `2 ^ k * κ` for each bit. Then sparse send-receive costs only a constant
times `κ`, and a constant number of guessed bits for each position.

The batch `U` has `2 ^ k * n` arrays of `2 ^ k * 2 ^ s` positions. An array is light if its traffic is at most `t`, and
then its flagged items are gathered into `2 ^ s` slots. The at most `t'` heavy arrays are gathered into `n` slots. In
both cases the passes touch only one part in `2 ^ k` of the batch. -/
theorem sendsSparsely (short : Multiprefix O N (s + 1) (2 ^ k * κ) w) (long : Multiprefix O N (k + s + 3) (2 ^ k * κ) w)
    (arrays : Fintype.card U = 2 ^ k * n) (batch : N ∣ n) (four : 4 ≤ n) (keys : k ≤ s) (large : 2 ≤ s)
    (light : sparsity * t ≤ 2 ^ s) (heavy : sparsity * t' ≤ n) (wide : w ≤ v) :
    SendsSparsely O U (k + s) (t' * t) v (2 ^ 30 * (Fintype.card U * 2 ^ (k + s) * (κ * v + O.guessPrice))) := by
  intro J A _ _ _ _ length senders
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty U := Fintype.card_pos_iff.1 (arrays ▸ Nat.mul_pos (Nat.two_pow_pos k) (by omega))
  have positions : Fintype.card A = 2 ^ (k + s) := by rw [card_strings, length]
  have lightArray := light_mail short length senders keys large light wide
  rw [← positions] at senders
  have anyArray := mail_by_full_pass (length ▸ long) senders wide
  obtain ⟨size, small, ⟨S⟩⟩ := Selection.exists_gathering four heavy k U (by omega)
  refine (mail_in_batch senders (by have := long.wide; omega) S lightArray anyArray (arrays ▸ batch.mul_left _)
    (by simpa using batch)).le ?_
  rw [arrays, positions, Fintype.card_fin, Nat.pow_add 2 k s]
  linarith [Nat.mul_le_mul_right (14 * (2 ^ k * 2 ^ s * v) + O.guessPrice) small,
    Nat.zero_le (2 ^ k * n * O.guessPrice), Nat.zero_le (2 ^ k * n * (2 ^ k * 2 ^ s) * v),
    Nat.le_mul_of_pos_left (2 ^ k * n * O.guessPrice) (by positivity : 0 < 2 ^ k * 2 ^ s),
    Nat.le_mul_of_pos_left (2 ^ k * n * (2 ^ k * 2 ^ s) * v) (Nat.pos_of_mul_pos_left long.pos)]

end Superlinear.Recursion
