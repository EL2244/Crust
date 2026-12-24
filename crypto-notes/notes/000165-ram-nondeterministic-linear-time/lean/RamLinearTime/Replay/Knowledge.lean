import RamLinearTime.Replay.Records
import Shared.Complexity.WordRAM.CompileExpr

/-! # What the replayer knows as it goes through the blocks

The replayer reruns the blocks of a set `S` in the order of time and skips the others. It keeps one table for the memory and never
clears it: a cell that a skipped block has changed is stale, but a block that needs the cell receives a record for it. This file has the
invariant and the reasons why it is kept (compare Section 6.1), with no program in sight. -/

namespace RamLinearTime.Replay.Computation

open Complexity.WordRAM.Compile (address address_inj)

variable {M : Automaton} (P : Computation M) (S : Finset ℕ)

/-- The replayer has come to step `i`, and can go on until step `limit` without receiving anything. -/
structure Knows (i limit : ℕ) (memory count buffer log : ℕ → ℕ) : Prop where
  /-- Its table is right about the cells that have never been accessed, and about those that are going to be. -/
  memory_eq : ∀ α, (∀ k < i, M.cell k ≠ α) ∨ (∃ j, i ≤ j ∧ j < limit ∧ M.cell j = α) → memory α = M.memory i α
  count_le : ∀ e, count e ≤ i
  count_eq : ∀ e ∈ P.packets, P.writer e ∈ S → count e = (P.written i e).length
  /-- It has all that the blocks of `S` have written so far, whoever the readers may be. -/
  buffer_eq : ∀ e ∈ P.packets, P.writer e ∈ S → ∀ f, buffer (address e f) = (P.written i e).getD f 0
  log_eq : ∀ k < i, k / P.blockLength ∈ S → log k = P.report k

theorem knows_zero : P.Knows S 0 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
  ⟨fun _ _ => rfl, fun _ => le_rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, nofun⟩

namespace Knows

variable {P S} {i limit p e : ℕ} {memory memory' count buffer log : ℕ → ℕ}

theorem found (h : P.Knows S i limit memory count buffer log) (lt : i < limit) : memory (M.cell i) = M.found i :=
  h.memory_eq _ (.inr ⟨i, le_rfl, lt, rfl⟩)

/-- Rerunning a step. Its record is appended to the packet that its tag names. -/
theorem step (h : P.Knows S i limit memory count buffer log) :
    P.Knows S (i + 1) limit (fun α => if α = M.cell i then M.left i else memory α)
      (fun e => if e = P.tag i then count (P.tag i) + 1 else count e)
      (fun a => if a = address (P.tag i) (count (P.tag i)) then P.record i else buffer a)
      (fun k => if k = i then P.report i else log k) where
  memory_eq α needed := by
    rw [M.memory_succ, Function.update_apply, h.memory_eq α (by grind)]
  count_le e := by have := h.count_le; grind
  count_eq e packet mem := by
    have := h.count_eq e packet mem
    rw [written_succ]
    grind
  buffer_eq e packet mem f := by
    have := h.count_eq e packet mem
    simp only [written_succ, address_inj, h.buffer_eq e packet mem]
    grind
  log_eq k lt mem := by have := h.log_eq k; grind

/-- Skipping a block. -/
theorem skip (h : P.Knows S (p * P.blockLength) limit memory count buffer log) (block : p < P.blocks) (out : p ∉ S) :
    P.Knows S ((p + 1) * P.blockLength) ((p + 1) * P.blockLength) memory count buffer log := by
  have le : p * P.blockLength ≤ (p + 1) * P.blockLength := Nat.mul_le_mul_right _ p.le_succ
  have same (e) (packet : e ∈ P.packets) (mem : P.writer e ∈ S) : P.written ((p + 1) * P.blockLength) e = P.written (p * P.blockLength) e :=
    written_eq packet le (block_le_steps block) fun k le lt eq => out (block_eq le lt ▸ eq ▸ mem)
  refine ⟨?_, fun e => (h.count_le e).trans le, fun e packet mem => same e packet mem ▸ h.count_eq e packet mem,
    fun e packet mem => same e packet mem ▸ h.buffer_eq e packet mem,
    fun k lt mem => h.log_eq k (Nat.lt_of_not_le fun le => out (block_eq le lt ▸ mem)) mem⟩
  rintro α (never | ⟨j, _, _, -⟩)
  · rw [h.memory_eq α (.inl fun k lt => never k (lt.trans_le le)), M.memory_eq_of_unaccessed le fun k _ => never k]
  · omega

/-- Once the table has taken in the records that a block receives, the whole block can be rerun. -/
theorem receive (h : P.Knows S (p * P.blockLength) limit memory count buffer log) (block : p < P.blocks)
    (entered : ∀ α, memory α = M.memory (p * P.blockLength) α ∨ (∃ e < P.names, ∃ r ∈ P.inbox p e, r / P.base = α) →
      memory' α = M.memory (p * P.blockLength) α) :
    P.Knows S (p * P.blockLength) ((p + 1) * P.blockLength) memory' count buffer log := by
  refine { h with memory_eq := fun α needed => entered α ?_ }
  by_cases never : ∀ k < p * P.blockLength, M.cell k ≠ α
  · exact .inl (h.memory_eq α (.inl never))
  obtain ⟨j, le, lt, same⟩ := needed.resolve_left never
  obtain ⟨k, earlier, rfl⟩ : ∃ k < p * P.blockLength, M.cell k = α := by simpa using never
  exact .inr (inbox_complete block earlier le lt same.symm)

/-- The packets of the blocks that have been rerun are left over in full. -/
theorem leftover (h : P.Knows S (p * P.blockLength) limit memory count buffer log) (block : p < P.blocks)
    (packet : e ∈ P.packets) (mem : P.writer e ∈ S) (earlier : P.writer e < p) (f : ℕ) :
    buffer (address e f) = (P.content e).getD f 0 := by
  rw [h.buffer_eq e packet mem, content, written_eq packet (Nat.mul_le_mul_right _ block.le) le_rfl]
  exact fun k le within eq => Nat.not_lt.2 le ((lt_block_iff within).1 (eq ▸ earlier))

end Knows

end RamLinearTime.Replay.Computation
