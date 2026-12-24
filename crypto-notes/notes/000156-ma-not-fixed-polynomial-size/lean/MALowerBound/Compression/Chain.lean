import MALowerBound.Census
import MALowerBound.Compression.Language

/-!
# Many rounds, with their counts as advice

A long chain of rounds has too many counts to be combined into one. But a machine that is told all of them can follow
the chain to its end, and in binary they are short: each round takes a logarithmic number of bits. This is the second
half of Step 3 in the proof of Proposition 9.3.
-/

noncomputable section

namespace MALowerBound

open Complexity

variable {O : Lang} {α : Type} {e : α → Tree} {β : α → Type} [∀ a, Coded (β a)] {n : α → ℕ}

theorem psize_range_map {f : ∀ a, ℕ → β a} {b : α → ℕ} (hn : PBound e n) (hb : PBound e b)
    (le : ∀ a, ∀ i < n a, (enc (f a i)).size ≤ b a) : PSize e fun a => (List.range (n a)).map (f a) :=
  PBound.of_le (n := fun a => n a * (b a + 1) + 1) (by ptime) fun a =>
    (size_enc_list_le (List.forall_mem_map.2 fun i hi => le a i (List.mem_range.1 hi))).trans (by simp)

/-- **A chain of rounds**, through the short states `σ a 0, …, σ a (n a)`. -/
theorem ByCensus.chain {σ : ∀ a, ℕ → β a} {next : ∀ a, ℕ × β a → β a} {b : α → ℕ}
    (round : ByCensus O (ext e fun a => ℕ × β a) fun p => next p.1 p.2)
    (succ : ∀ a i, σ a (i + 1) = next a (i, σ a i)) (start : PTime e fun a => σ a 0) (hn : PBound e n)
    (hb : PBound e b) (small : ∀ a i, (enc (σ a i)).size ≤ b a) :
    ∃ (counts : α → List (Binary ℕ)) (most : α → ℕ), PBound e most ∧
      (∀ a, (counts a).length = n a ∧ ∀ N ∈ counts a, N.val ≤ most a) ∧
      ByCensus O (fun a => enc (e a, counts a)) fun a => σ a (n a) := by
  obtain ⟨Run, count, inNP, few, -, run, sound⟩ := round
  obtain ⟨first, fast, first_eq⟩ := PTime.exists_on_trees (f := fun a => enc (σ a 0)) start .nil
  obtain ⟨most, hmost, le⟩ := PBound.uniform (m := fun a x => (enc (count ⟨a, x⟩)).size)
    (k := fun a => 2 * n a + 1 + b a + 1) few (by ptime)
  replace le (a : α) (i : ℕ) (hi : i < n a) := le a (i, σ a i) <| by
    have := small a i
    change (enc i).size + (enc (σ a i)).size + 1 ≤ _
    rw [size_enc_nat]
    omega
  let counts (a : α) := (List.range (n a)).map fun i => count ⟨a, i, σ a i⟩
  refine ⟨fun a => (counts a).map .mk, most, hmost, fun a => ⟨by simp [counts], ?_⟩, ?_⟩
  · simp only [counts, List.forall_mem_map, List.mem_range]
    exact fun i hi => le_trans (by rw [size_enc_nat]; omega) (le a i hi)
  have short := PSize.pair (f := e) PBound.size ((psize_range_map hn hmost le).pair
    (psize_range_map (f := fun a i => enc (σ a i)) (hn.add (.const 1)) hb fun a i _ => small a i))
  -- The machine guesses the parts of its input and all the states, and checks a run for each round.
  refine .of_guess (X := Tree × List ℕ × List Tree)
    (fun x w => (x = enc (w.1, w.2.1.map Binary.mk) ∧ w.2.2.getD 0 .nil = first w.1) ∧
      ∀ i < w.2.1.length, (enc (w.1, i, w.2.2.getD i .nil), w.2.1.getD i 0, w.2.2.getD (i + 1) .nil) ∈ Run)
    (fun _ _ => 0) (fun w => w.2.2.getD w.2.1.length .nil)
    (fun a => (e a, counts a, (List.range (n a + 1)).map fun i => enc (σ a i)))
    (.guard (by polytime [fast.polyTime]) (Robust.all (by ptime) (inNP.pull _ (show PTime _ _ by polytime))))
    (by ptime) (short.pull _ PTree.self.fst) (fun a => ⟨⟨rfl, by simp [first_eq]⟩, fun i hi => ?_⟩) ?_
  · have hi : i < n a := by simpa [counts] using hi
    simpa [counts, hi, Nat.lt_succ_of_lt hi, succ] using
      show (enc (e a, i, enc (σ a i)), _) ∈ Run from run ⟨a, i, σ a i⟩
  rintro a ⟨x, numbers, states⟩ ⟨⟨input, head⟩, runs⟩ -
  obtain ⟨rfl, same⟩ := Prod.mk.inj (enc_injective input)
  obtain rfl : counts a = numbers := List.map_injective_iff.2 (fun _ _ => Binary.mk.inj) same
  have follows (i : ℕ) (hi : i ≤ n a) : states.getD i .nil = enc (σ a i) := by
    induction i with
    | zero => exact head.trans (first_eq a)
    | succ i ih =>
      have := runs i (by simpa [counts] using Nat.lt_of_succ_le hi)
      rw [ih (by omega)] at this
      rw [succ]
      exact (sound ⟨a, i, σ a i⟩ _ _ this (by simp [counts, Nat.lt_of_succ_le hi])).2
  exact ⟨rfl, by simpa [counts] using follows (n a) le_rfl⟩

/-- The counts as further advice for a slow machine. They take `O(log s)` bits for each round. -/
theorem ByCensus.chain_with_advice {advice : α → Tree} {s b : α → ℕ} {σ : ∀ a, ℕ → β a} {next : ∀ a, ℕ × β a → β a}
    (round : ByCensus O (ext (slow advice s) fun a => ℕ × β a) fun p => next p.1 p.2)
    (succ : ∀ a i, σ a (i + 1) = next a (i, σ a i)) (start : PTime (slow advice s) fun a => σ a 0)
    (hn : PBound (slow advice s) n) (hb : PBound (slow advice s) b) (small : ∀ a i, (enc (σ a i)).size ≤ b a) :
    ∃ (counts : α → Tree) (c : ℕ), (∀ a, (advice a).size ≤ s a → (counts a).size ≤ c * (n a * ((s a).log2 + 1)) + 1) ∧
      ByCensus O (slow (fun a => .node (advice a) (counts a)) s) fun a => σ a (n a) := by
  obtain ⟨counts, most, hmost, few, census⟩ := round.chain succ start hn hb small
  obtain ⟨c, digits⟩ := exists_few_digits hmost
  refine ⟨fun a => enc (counts a), 4 * c + 6, fun a short => ?_,
    census.pull (fun a => a) ((PTree.self.fst.fst.node PTree.self.snd).node PTree.self.fst.snd)⟩
  refine (size_enc_list_le (k := 4 * (c * ((s a).log2 + 1) + 1) + 1) fun N hN => ?_).trans ?_
  · have lt := ((few a).2 N hN).trans_lt (digits a short)
    have : N.val.log2 ≤ c * ((s a).log2 + 1) :=
      if zero : N.val = 0 then by simp [zero] else ((Nat.log2_lt zero).2 lt).le
    exact (Tree.size_ofBits_le _).trans (by simpa using this)
  · rw [(few a).1, Nat.mul_left_comm (4 * c + 6), add_mul, mul_assoc]
    exact Nat.succ_le_succ (Nat.mul_le_mul_left _ (by omega))

end MALowerBound
