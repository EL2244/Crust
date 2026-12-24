import CoinFlipping.Definitions

/-!
# Every deterministic protocol is defeated by some failure pattern

The players get their inputs, and fail, in `m` blocks. The paper quotes the lower bound for crash faults. Since our
faulty players need not stay silent, we prove an easier relative: in each round, two blocks may lose some of the
messages that they send.

The proof is the usual chain argument. Two executions that look the same to all but two blocks must have the same
decision. A chain of such executions leads from the inputs all `false` to the inputs all `true`.
-/

noncomputable section

namespace CoinFlipping

open Finset Function

/-- The faults of one round: the blocks `a` and `b` lose their messages along the given links. -/
structure Fault (m : ℕ) where
  (a b : Fin m)
  links : Finset (Fin m × Fin m)

/-- A failure pattern: an input for each block, and the faults of each round. -/
structure Pattern (m r : ℕ) where
  input : Fin m → Bool
  fault : Fin r → Fault m

/-- A division of the players into blocks, and a message to send in place of one that is lost. -/
structure Network (n m : ℕ) (Msg : Type) where
  block : Fin n → Fin m
  silence : Msg

variable {n m r : ℕ} {Msg : Type}

namespace Pattern

/-- In round `k`, the messages from block `u` to block `v` are lost. -/
def Loses (F : Pattern m r) (k : ℕ) (u v : Fin m) : Prop :=
  ∃ h : k < r, (u = (F.fault ⟨k, h⟩).a ∨ u = (F.fault ⟨k, h⟩).b) ∧ (u, v) ∈ (F.fault ⟨k, h⟩).links

/-- The blocks that are faulty in some round. -/
def faulty (F : Pattern m r) : Finset (Fin m) := (univ.image fun k => (F.fault k).a) ∪ univ.image fun k => (F.fault k).b

theorem card_faulty_le (F : Pattern m r) : #F.faulty ≤ 2 * r :=
  (card_union_le _ _).trans ((add_le_add card_image_le card_image_le).trans (by simp [two_mul]))

theorem Loses.faulty {F : Pattern m r} {k : ℕ} {u v : Fin m} (h : F.Loses k u v) : u ∈ F.faulty := by
  obtain ⟨_, rfl | rfl, -⟩ := h <;> simp [Pattern.faulty]

/-- The pattern with other faults in round `k`. -/
def set (F : Pattern m r) (k : Fin r) (f : Fault m) : Pattern m r := ⟨F.input, update F.fault k f⟩

theorem loses_set {F : Pattern m r} {k : Fin r} {f : Fault m} {u v : Fin m} :
    (F.set k f).Loses k u v ↔ (u = f.a ∨ u = f.b) ∧ (u, v) ∈ f.links := by
  simp [Loses, set]

/-- Patterns as tuples, for counting them. -/
def equiv : Pattern m r ≃ (Fin m → Bool) × (Fin r → Fin m × Fin m × Finset (Fin m × Fin m)) where
  toFun F := (F.input, fun k => ((F.fault k).a, (F.fault k).b, (F.fault k).links))
  invFun p := ⟨p.1, fun k => ⟨(p.2 k).1, (p.2 k).2.1, (p.2 k).2.2⟩⟩

instance : Fintype (Pattern m r) := .ofEquiv _ equiv.symm

theorem card_le (h : r ≤ m) : Fintype.card (Pattern m r) ≤ 2 ^ (3 * m ^ 3) := calc
  _ = 2 ^ m * (m * m * 2 ^ (m * m)) ^ r := by simp [Fintype.card_congr equiv, mul_assoc]
  _ ≤ 2 ^ m ^ 3 * (2 ^ (m * m) * 2 ^ (m * m)) ^ m :=
    Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (Nat.le_self_pow (by omega) m)) <|
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) r).trans (Nat.pow_le_pow_right (by positivity) h)
  _ = _ := by rw [← pow_add, ← pow_mul, ← pow_add]; congr 1; ring

end Pattern

namespace Network

/-! ## Executions

In round `k` of a deterministic protocol, player `i` with history `h` sends `send k i h j` to player `j`. -/

variable (W : Network n m Msg) (send : ℕ → Fin n → History n Msg → Fin n → Msg)

open Classical in
/-- What arrives of the messages `x` of round `k`. -/
def deliver (F : Pattern m r) (k : ℕ) (x : Fin n → Fin n → Msg) (i j : Fin n) : Msg :=
  if F.Loses k (W.block i) (W.block j) then W.silence else x i j

/-- The first `k` rounds under the pattern `F`. -/
def execution (F : Pattern m r) : ℕ → Transcript n (Fin n → Msg)
  | 0 => []
  | k + 1 => execution F k ++ [W.deliver F k fun i => send k i (history (F.input ∘ W.block) (execution F k) i)]

/-- The history of player `i` after `k` rounds under the pattern `F`. -/
def view (F : Pattern m r) (k : ℕ) (i : Fin n) : History n Msg := history (F.input ∘ W.block) (W.execution send F k) i

/-- After `k` rounds, the two executions look the same to all but two blocks. -/
def Similar (k : ℕ) (F F' : Pattern m r) : Prop :=
  ∃ a b, ∀ i, W.block i ≠ a → W.block i ≠ b → W.view send F k i = W.view send F' k i

variable {W send}

theorem execution_congr {send' : ℕ → Fin n → History n Msg → Fin n → Msg} {F F' : Pattern m r} {k : ℕ}
    (input : F.input = F'.input) (earlier : ∀ l < k, send l = send' l ∧ F.Loses l = F'.Loses l) :
    W.execution send F k = W.execution send' F' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [execution, execution, ih fun l hl => earlier l (by omega), input, (earlier k (by omega)).1]
    unfold deliver
    rw [(earlier k (by omega)).2]

/-- A player's next history consists of its present one, what it sends and what it receives. -/
theorem view_set_succ (F : Pattern m r) (k : Fin r) (f : Fault m) (i : Fin n) :
    W.view send (F.set k f) (k + 1) i =
      let h := W.view send F k i
      let x := W.deliver (F.set k f) k fun j => send k j (W.view send F k j)
      ⟨h.input, h.sent ++ [fun j => x i j], h.received ++ [fun j => x j i]⟩ := by
  have : W.execution send (F.set k f) k = W.execution send F k := execution_congr rfl fun l hl => ⟨rfl, by
    funext u v
    simp [Pattern.Loses, Pattern.set, update_apply, Fin.ext_iff, hl.ne]⟩
  rw [view, execution, this]
  simp only [history, List.map_append]
  rfl

/-! ## The chain argument -/

variable {D : Type} {d : Pattern m r → D}

/-- A quantity that is equal on similar executions of `k + 1` rounds is equal on similar executions of `k` rounds. -/
theorem similar_step (k : Fin r) (hd : ∀ F F', W.Similar send (k + 1) F F' → d F = d F') (F F' : Pattern m r)
    (similar : W.Similar send k F F') : d F = d F' := by
  -- The faults of round `k` do not matter: restore the links one at a time, each noticed only by its two ends.
  have restore (F : Pattern m r) (f : Fault m) (c : Fin m) : d (F.set k f) = d (F.set k ⟨c, c, ∅⟩) := by
    obtain ⟨a, b, links⟩ := f
    induction links using Finset.induction_on with
    | empty => exact hd _ _ ⟨a, b, fun i _ _ => by simp [view_set_succ, deliver, Pattern.loses_set]⟩
    | insert link links _ ih =>
      refine (hd _ _ ⟨link.1, link.2, fun i h₁ h₂ => ?_⟩).trans ih
      simp [view_set_succ, deliver, Pattern.loses_set, Prod.ext_iff, h₁, h₂]
  have any (F : Pattern m r) (f : Fault m) : d (F.set k f) = d F := by
    rw [restore F f f.a, ← restore F (F.fault k), Pattern.set, update_eq_self]
  -- So we may silence the two blocks that can tell the executions apart.
  obtain ⟨a, b, same⟩ := similar
  rw [← any F ⟨a, b, univ⟩, ← any F' ⟨a, b, univ⟩]
  refine hd _ _ ⟨a, b, fun i ha hb => ?_⟩
  have : (W.deliver (F.set k ⟨a, b, univ⟩) k fun j => send k j (W.view send F k j)) =
      W.deliver (F'.set k ⟨a, b, univ⟩) k fun j => send k j (W.view send F' k j) := by
    funext j l
    by_cases h : W.block j = a ∨ W.block j = b
    · simp [deliver, Pattern.loses_set, h]
    · simp [deliver, Pattern.loses_set, h, same j (not_or.1 h).1 (not_or.1 h).2]
  rw [view_set_succ, view_set_succ, this, same i ha hb]

/-- A quantity that is equal on similar executions is constant. -/
theorem const_of_similar (hm : 0 < m) (hd : ∀ F F', W.Similar send r F F' → d F = d F') (F F' : Pattern m r) :
    d F = d F' := by
  have start : ∀ F F', W.Similar send 0 F F' → d F = d F' := by
    suffices ∀ k ≤ r, (∀ F F', W.Similar send k F F' → d F = d F') → ∀ F F', W.Similar send 0 F F' → d F = d F' from
      this r le_rfl hd
    intro k
    induction k with
    | zero => exact fun _ h => h
    | succ k ih => exact fun hk h => ih (by omega) (similar_step ⟨k, hk⟩ h)
  -- Change the inputs one block at a time.
  have hybrid (S : Finset (Fin m)) : d F = d ⟨fun u => if u ∈ S then F'.input u else F.input u, F'.fault⟩ := by
    induction S using Finset.induction_on with
    | empty => exact start _ _ ⟨⟨0, hm⟩, ⟨0, hm⟩, fun i _ _ => by simp [view, execution, history]⟩
    | insert u S _ ih => exact ih.trans (start _ _ ⟨u, u, fun i h _ => by simp [view, execution, history, h]⟩)
  simpa using hybrid univ

variable (W send)

/-- The players in `Q` and those in the faulty blocks. -/
def corrupted (F : Pattern m r) (Q : Finset (Fin n)) : Finset (Fin n) := Q ∪ univ.filter (W.block · ∈ F.faulty)

/-- Every deterministic protocol fails on some pattern. It fails so clearly that excusing any set `Q` of players smaller
than half a block does not save it. -/
theorem exists_defeating_pattern (decide : Fin n → History n Msg → Option Bool) (hm : 4 * r + 3 ≤ m) :
    ∃ F : Pattern m r, ∀ Q : Finset (Fin n), (∀ u, 2 * #Q < #{i | W.block i = u}) →
      ¬Agreed (W.corrupted F Q) (F.input ∘ W.block) fun i => decide i (W.view send F r i) := by
  by_contra! correct
  choose Q small agreed using correct
  -- Any two executions have a common honest player outside any two blocks.
  have witness (F F' : Pattern m r) (a b : Fin m) :
      ∃ i, W.block i ≠ a ∧ W.block i ≠ b ∧ i ∉ W.corrupted F (Q F) ∧ i ∉ W.corrupted F' (Q F') := by
    obtain ⟨u, -, hu⟩ := exists_mem_notMem_of_card_lt_card
        (s := insert a (insert b (F.faulty ∪ F'.faulty))) (t := univ) <| by
      rw [card_univ, Fintype.card_fin]
      linarith [card_insert_le a (insert b (F.faulty ∪ F'.faulty)), card_insert_le b (F.faulty ∪ F'.faulty),
        card_union_le F.faulty F'.faulty, F.card_faulty_le, F'.card_faulty_le]
    obtain ⟨i, hi, honest⟩ := exists_mem_notMem_of_card_lt_card (s := Q F ∪ Q F') (t := {i | W.block i = u}) <| by
      linarith [small F u, small F' u, card_union_le (Q F) (Q F')]
    obtain rfl := (mem_filter.1 hi).2
    simp only [mem_insert, mem_union, not_or] at hu honest
    exact ⟨i, by simp [corrupted, hu, honest]⟩
  have m0 : 0 < m := by omega
  choose i _ _ honest _ using fun F => witness F F ⟨0, m0⟩ ⟨0, m0⟩
  -- So by agreement the decision is the same on all patterns, which contradicts validity.
  have const := const_of_similar (W := W) (send := send) (d := fun F => decide (i F) (W.view send F r (i F))) m0 <| by
    rintro F F' ⟨a, b, same⟩
    obtain ⟨j, ha, hb, hF, hF'⟩ := witness F F' a b
    exact ((agreed F).agreement _ (honest F) j hF).trans <|
      (congrArg _ (same j ha hb)).trans ((agreed F').agreement j hF' _ (honest F'))
  let all (b : Bool) : Pattern m r := ⟨fun _ => b, fun _ => ⟨⟨0, m0⟩, ⟨0, m0⟩, ∅⟩⟩
  have valid (b : Bool) := (agreed (all b)).validity b (fun _ _ => rfl) _ (honest _)
  exact absurd ((valid true).symm.trans ((const (all true) (all false)).trans (valid false))) (by simp)

end Network

end CoinFlipping
