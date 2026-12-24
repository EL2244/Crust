import LogDepthKeys.Affine.Statement
import LogDepthKeys.Basic
import LogDepthKeys.Circuits.Joint
import Shared.Probability.Basic
import Shared.Probability.Part

/-!
# From one message to the whole conversation (Corollary 7.9)

Theorem 7.8 speaks of one message at a time. Two facts about the whole conversation follow. It is shallow, because all
coefficients are prepared at once, and then each message takes depth 2. And its distribution depends only on the plain
messages, by induction on their number.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Matrix Function

/-- Two experiments have the same result if their histories are equally distributed, and they go on in the same way from
the same history. -/
theorem bind_eq_of_history {Ω α β : Type} [Finite Ω] [Nonempty Ω] {X X' : Ω → α} {f f' : Ω → Law β} (h : law X = law X')
    (next : ∀ r r', X r = X' r' → f r = f' r') : (unif Ω).bind f = (unif Ω).bind f' := by
  obtain ⟨e, he⟩ := exists_perm_of_law_eq h
  rw [Law.bind_congr _ fun r => next r (e r) (he r).symm, ← law_bind e f', law_bijective e.bijective]

namespace AffineEncoding

variable {ι : Type} [Fintype ι] {M : ℕ} {x x' : ℕ → AffineInput ι}

/-- A message does not depend on the inputs and the coins of later messages. -/
theorem send_congr (E : AffineEncoding ι M) {r r' : Fin M → Str E.coins} (b : Fin M × Fin E.length)
    (h : ∀ j ≤ b.1, (x j, r j) = (x' j, r' j)) : E.send x r b = E.send x' r' b := by
  obtain ⟨α, β, b', earlier | rfl, label⟩ := E.is_label b
  · rw [label, label, h _ le_rfl, send_congr E b' fun j hj => h j (hj.trans earlier.le)]
  · simp [label, h _ le_rfl]
termination_by b.1.val

/-! ## Depth -/

/-- The matrix, the vector and the coins of one sender, read off her bits. -/
def unpack (c : ℕ) : (ι × ι ⊕ ι ⊕ Fin c → F2) →ₗ[F2] AffineInput ι × Str c := F2.linearMap <| .mk'
  (fun v => ((.of fun i i' => v (.inl (i, i')), fun i => v (.inr (.inl i))), fun k => v (.inr (.inr k)))) fun _ _ => rfl

/-- The encoded messages, as a function of the bits of all the senders. -/
abbrev conversation (E : AffineEncoding ι M) (sender : ℕ → Party) : Conversation where
  Coin := Fin M × (ι × ι ⊕ ι ⊕ Fin E.coins)
  Bit := Fin M × Fin E.length
  owner c := sender c.1
  messages := M
  sender := sender
  turn b := b.1
  turn_lt b := b.1.isLt
  transcript y :=
    E.send (fun j => if h : j < M then (unpack _ (y ⟨⟨j, h⟩, ·⟩)).1 else 0) fun j => (unpack _ (y ⟨j, ·⟩)).2

/-- Once the sender has prepared her coefficients, a message takes depth 2. -/
theorem hasDepth_transcript (E : AffineEncoding ι M) (sender : ℕ → Party) {k : ℕ}
    (hk : Fintype.card (ι × ι ⊕ ι ⊕ Fin E.coins) ≤ 2 ^ k) (b : Fin M × Fin E.length) :
    HasDepth ((E.conversation sender).prepared (sender b.1) k ∪ (E.conversation sender).heard b.1) 2
      ((E.conversation sender).transcript · b) := by
  have prepared (α : AffineInput ι × Str E.coins →ₗ[F2] F2) :
      (fun y => α (unpack _ (y ⟨b.1, ·⟩))) ∈ (E.conversation sender).prepared (sender b.1) k :=
    HasDepth.mono (.linear (d := 0) (α ∘ₗ unpack _) hk fun i => .input ⟨(b.1, i), rfl, rfl⟩) (by omega)
  obtain ⟨α, β, b', earlier | rfl, label⟩ := E.is_label b
  · refine .congr (.add (.mul (.input (.inl (prepared α))) (.input (.inr ⟨b', earlier, rfl⟩)))
      (.input (.inl (prepared β)))) fun y => (label _ _).trans ?_
    rw [dite_eq_left b.1.isLt]
  · refine .congr (.input (.inl (prepared β))) fun y => (label _ _).trans ?_
    rw [dite_eq_left b.1.isLt, LinearMap.zero_apply, zero_mul, zero_add]

/-- **Corollary 7.9 (a).** Fewer than `L` encoded messages are sent in depth `O(L)`. -/
theorem sendable (E : AffineEncoding ι M) {L : ℕ} (hM : M < L) (hι : Fintype.card ι ≤ 2 ^ L) (coins : E.coins ≤ 2 ^ L)
    (length : E.length ≤ 2 ^ L) : E.Sendable (2 ^ (23 * L)) (23 * L : ℕ) := fun sender => by
  have few : Fintype.card (ι × ι ⊕ ι ⊕ Fin E.coins) ≤ 2 ^ (4 * L) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact Size.add (Size.mul hι hι le_rfl) (Size.add (c := L + 1) hι coins (by omega)) (by omega)
  have messages : Fintype.card (Fin M) ≤ 2 ^ L := Size.of_le ((Fintype.card_fin M).trans_le hM.le)
  obtain ⟨P, coin, bit, size, depth, held, -⟩ := (E.conversation sender).exists_protocol (D := 5 * L) 0 (fun _ => 2)
    ((Fintype.card_prod ..).trans_le (Size.mul messages few (by omega)))
    ((Fintype.card_prod ..).trans_le (Size.mul messages ((Fintype.card_fin _).trans_le length) (by omega)))
    (E.hasDepth_transcript sender (Size.mono few (by omega)))
    (by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; omega) fun _ => .const 0
  refine ⟨P, Size.mono size (by omega), depth.mono (Nat.cast_le.2 (by omega)), coin.symm, bit, held.sender,
    fun c => by simpa using held.owner (coin.symm c), held.turn, fun x r => funext fun i => ?_⟩
  refine (held.transcript _ i).trans (E.send_congr _ fun j _ => ?_)
  simp only [dite_eq_left j.isLt, Function.comp_apply, Equiv.symm_apply_apply]
  rfl

/-! ## Privacy -/

/-- The first `j` encoded messages, followed by zeros. -/
def history (E : AffineEncoding ι M) (x : ℕ → AffineInput ι) (j : ℕ) (r : Fin M → Str E.coins)
    (b : Fin M × Fin E.length) : F2 :=
  if b.1.val < j then E.send x r b else 0

/-- The coins of a message can be drawn after the earlier messages have been sent. -/
theorem law_history_succ (E : AffineEncoding ι M) (x : ℕ → AffineInput ι) (j : Fin M) :
    law (E.history x (j + 1)) = (unif _).bind fun r => (law fun s l => E.send x (update r j s) (j, l)).map
      fun message b => if b.1 = j then message b.2 else E.history x j r b := by
  rw [(isPart_update (K := fun _ => Str E.coins) j).law_eq]
  refine Law.bind_congr _ fun r => law_congr fun s => funext fun ⟨i, l⟩ => ?_
  obtain earlier | rfl | later := lt_trichotomy i j
  · have same : E.send x (update r j s) (i, l) = E.send x r (i, l) :=
      E.send_congr _ fun k hk => by rw [update_of_ne (hk.trans_lt earlier).ne]
    simp only [history, same, ite_eq_right earlier.ne, ite_eq_left (Fin.lt_def.1 earlier), ite_eq_left (Nat.lt_add_right 1 earlier)]
  · simp only [history, Nat.lt_add_one, ite_true]
  · have : ¬i.val < j ∧ ¬i.val < j + 1 := by omega
    simp only [history, this, later.ne', ite_false]

/-- **Corollary 7.9 (b).** The distribution of the encoded messages depends only on the plain messages. -/
theorem hides (E : AffineEncoding ι M) (x x' : ℕ → AffineInput ι) (same : ∀ j ≤ M, plain x j = plain x' j) :
    law (E.send x) = law (E.send x') := by
  have whole (x) : E.send x = E.history x M := funext fun r => funext fun b => (ite_eq_left b.1.isLt).symm
  suffices ∀ j ≤ M, law (E.history x j) = law (E.history x' j) by rw [whole, whole, this M le_rfl]
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [E.law_history_succ x ⟨j, hj⟩, E.law_history_succ x' ⟨j, hj⟩]
    refine bind_eq_of_history (ih (by omega)) fun r r' h => ?_
    rw [h, E.hides_input ⟨j, hj⟩ x x' r r' (same _ hj) fun b (hb : b.1.val < j) => ?_]
    simpa only [history, ite_eq_left hb] using congrFun h b

end AffineEncoding

end LogDepthKeys
