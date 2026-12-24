import RamLinearTime.Certificate.Plan
import RamLinearTime.Programming.Automaton
import RamLinearTime.Replay.Packing

/-! # What is in the packets

A plan says only where the values go. Here we fill its packets with the records of an actual computation (Definition 5.2), and see
that the packets read by a block tell it all that it needs to know about the memory, and nothing false. -/

namespace RamLinearTime.Replay

/-- The computation of `M`, with a plan for it and a bound on its numbers. Two such numbers are paired as two digits in this base. -/
structure Computation (M : Automaton) extends Plan M.cell where
  base : ℕ
  below : M.Below base

namespace Computation

variable {M : Automaton} (P : Computation M)

abbrev steps : ℕ := P.blocks * P.blockLength

/-- The record of step `i`: its cell, and the value that it leaves there. `Automaton.stamped` puts the stamp into that value. -/
def record (i : ℕ) : ℕ := M.left i + P.base * M.cell i

/-- What a replay reports about step `i`: its state, and the value that it finds. -/
def report (i : ℕ) : ℕ := M.state i + P.base * M.found i

/-- The records that the first `i` steps put into the packet `e`. -/
def written (i e : ℕ) : List ℕ := ((List.range i).filter (P.tag · = e)).map P.record

def content (e : ℕ) : List ℕ := P.written P.steps e

/-- The records that the block `p` receives in the packet `e`. -/
def inbox (p e : ℕ) : List ℕ := if e ∈ P.packets ∧ P.reader e = p then P.content e else []

/-- The entry `f` of the XOR of some packets, which are padded with zeros. -/
def xorAt (f : ℕ) : List ℕ → ℕ
  | [] => 0
  | e :: terms => (P.content e).getD f 0 ^^^ xorAt f terms

variable {P} {i j k p e r : ℕ}

/-! ## Sizes -/

theorem record_lt (i : ℕ) : P.record i < P.base * P.base := Nat.add_mul_lt_mul_of_lt_of_lt (P.below.store ..) (P.below.address ..)

theorem report_lt (i : ℕ) : P.report i < P.base * P.base := Nat.add_mul_lt_mul_of_lt_of_lt (P.below.state i) (P.below.memory ..)

theorem record_mod (i : ℕ) : P.record i % P.base = M.left i := two_digits_mod (P.below.store ..) _

theorem record_div (i : ℕ) : P.record i / P.base = M.cell i := two_digits_div (P.below.store ..) _

theorem mem_content : r ∈ P.content e ↔ ∃ i, (i < P.steps ∧ P.tag i = e) ∧ P.record i = r := by
  simp [content, written]

theorem length_content_le (packet : e ∈ P.packets) : (P.content e).length ≤ P.packetLength :=
  (List.length_map ..).trans_le (P.card_le e packet)

theorem length_inbox_le (p e : ℕ) : (P.inbox p e).length ≤ P.steps := by
  unfold inbox
  split
  · exact (List.length_map ..).trans_le ((List.length_filter_le ..).trans_eq List.length_range)
  · exact Nat.zero_le _

theorem xorAt_lt {b : ℕ} (fits : P.base * P.base ≤ 2 ^ b) (f : ℕ) : ∀ terms, P.xorAt f terms < 2 ^ b
  | [] => Nat.two_pow_pos b
  | e :: terms => by
    refine Nat.xor_lt_two_pow (getD_lt (Nat.two_pow_pos b) (fun r mem => ?_) f) (xorAt_lt fits f terms)
    obtain ⟨i, -, rfl⟩ := mem_content.1 mem
    exact (record_lt i).trans_le fits

theorem xorAt_perm {l l' : List ℕ} (perm : l.Perm l') (f : ℕ) : P.xorAt f l = P.xorAt f l' := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => rw [xorAt, xorAt, ih]
  | swap => simp only [xorAt]; ac_rfl
  | trans _ _ a b => exact a.trans b

/-! ## Writing -/

theorem written_succ : P.written (i + 1) e = if P.tag i = e then P.written i e ++ [P.record i] else P.written i e := by
  split_ifs with tag <;> simp [written, List.range_succ, tag]

/-- A packet grows only while its writer runs. -/
theorem written_eq (packet : e ∈ P.packets) (le : i ≤ j) (within : j ≤ P.steps)
    (away : ∀ k, i ≤ k → k < j → k / P.blockLength ≠ P.writer e) : P.written j e = P.written i e := by
  induction j, le using Nat.le_induction with
  | base => rfl
  | succ j le ih =>
    rw [written_succ, ite_eq_right, ih (by omega) fun k le lt => away k le (by omega)]
    rintro rfl
    exact away j le j.lt_succ_self (P.linked j within packet).1.symm

theorem block_eq (le : p * P.blockLength ≤ i) (lt : i < (p + 1) * P.blockLength) : i / P.blockLength = p :=
  Nat.div_eq_of_lt_le le lt

theorem lt_block_iff (within : i < P.steps) : i / P.blockLength < p ↔ i < p * P.blockLength :=
  Nat.div_lt_iff_lt_mul (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt within))

theorem block_le_steps (lt : p < P.blocks) : (p + 1) * P.blockLength ≤ P.steps := Nat.mul_le_mul_right _ lt

/-! ## Reading -/

/-- Every record that a block receives holds the content of its cell at the start of the block. -/
theorem inbox_current (mem : r ∈ P.inbox p e) : r % P.base = M.memory (p * P.blockLength) (r / P.base) := by
  obtain ⟨⟨packet, rfl⟩, content⟩ := List.mem_ite_nil_right.1 mem
  obtain ⟨i, ⟨within, rfl⟩, rfl⟩ := mem_content.1 content
  obtain ⟨writer, j, link, reader⟩ := P.linked i within packet
  have before : i < P.reader (P.tag i) * P.blockLength := (lt_block_iff within).1 (writer ▸ P.forward _ packet)
  have after : P.reader (P.tag i) * P.blockLength ≤ j := reader ▸ Nat.div_mul_le_self ..
  rw [record_mod, record_div, M.memory_eq_left before fun k ik kp => link.2.2 k ik (by omega)]

/-- A block receives a record for each cell that it shares with an earlier block. -/
theorem inbox_complete (block : p < P.blocks) (earlier : k < p * P.blockLength) (le : p * P.blockLength ≤ j)
    (lt : j < (p + 1) * P.blockLength) (same : M.cell k = M.cell j) : ∃ e < P.names, ∃ r ∈ P.inbox p e, r / P.base = M.cell k := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    -- Follow the links back from `j` until one leaves the block.
    obtain ⟨i, -, link⟩ := exists_link (cell := M.cell) (earlier.trans_le le) same
    have cell : M.cell k = M.cell i := same.trans link.2.1
    rcases Nat.lt_or_ge i (p * P.blockLength) with outside | inside
    swap
    · exact ih i link.1 inside (link.1.trans lt) cell
    have within : j < P.steps := lt.trans_le (block_le_steps block)
    have packet := P.sent i j link within (block_eq le lt ▸ ((lt_block_iff (link.1.trans within)).2 outside).ne)
    obtain ⟨-, j', link', reader⟩ := P.linked i (link.1.trans within) packet
    rw [link'.right_unique link, block_eq le lt] at reader
    exact ⟨_, P.tag_lt i, _, List.mem_ite_nil_right.2 ⟨⟨packet, reader⟩, mem_content.2 ⟨i, ⟨link.1.trans within, rfl⟩, rfl⟩⟩,
      (record_div i).trans cell.symm⟩

/-! ## Time -/

open Finset

variable (P)

/-- The time that the replay of `q` spends on the block `p`: it looks through all the names of packets, recovers each record that `p`
receives, and reruns the steps. -/
def cost (q p : ℕ) : ℕ :=
  if p ∈ P.rerun q then ∑ e ∈ range P.names, (P.inbox p e).length * (P.terms + 1) + P.names + P.blockLength else 0

theorem sum_inbox_le (S : Finset ℕ) :
    ∑ p ∈ S, ∑ e ∈ range P.names, (P.inbox p e).length ≤ #{e ∈ P.packets | P.reader e ∈ S} * P.packetLength :=
  calc ∑ p ∈ S, ∑ e ∈ range P.names, (P.inbox p e).length
    _ = ∑ e ∈ range P.names with e ∈ P.packets ∧ P.reader e ∈ S, (P.content e).length := by
      rw [sum_comm, sum_filter]
      refine sum_congr rfl fun e _ => ?_
      by_cases packet : e ∈ P.packets <;> simp [inbox, apply_ite List.length, packet]
    _ ≤ ∑ e ∈ P.packets with P.reader e ∈ S, (P.content e).length := sum_le_sum_of_subset fun e mem => mem_filter.2 (mem_filter.1 mem).2
    _ ≤ _ := sum_le_card_nsmul _ _ _ fun e mem => length_content_le (mem_filter.1 mem).1

theorem sum_cost_le (q : ℕ) : ∑ p ∈ range P.blocks, P.cost q p + P.blocks ≤ 2 * (P.work q + P.names ^ 2) := by
  simp only [cost, ← sum_filter, sum_add_distrib, ← sum_mul, sum_const, smul_eq_mul, Plan.work]
  have rerun : {p ∈ range P.blocks | p ∈ P.rerun q} ⊆ P.rerun q := fun p mem => (mem_filter.1 mem).2
  have records := Nat.mul_le_mul ((sum_le_sum_of_subset rerun).trans (P.sum_inbox_le _)) (Nat.add_le_add_left P.terms_pos P.terms)
  have names := Nat.mul_le_mul_right P.names ((card_filter_le _ (· ∈ P.rerun q)).trans ((card_range _).trans_le P.blocks_le))
  have steps := Nat.mul_le_mul_right P.blockLength (card_le_card rerun)
  linarith [P.blocks_le, Nat.le_mul_self P.names, Nat.zero_le (#(P.rerun q) * P.blockLength)]

end Computation

end RamLinearTime.Replay
